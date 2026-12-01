#!/usr/bin/env python3
"""Freeze Option A equal-N plasma controls and WarpX PR #7586 verification into JSON."""
from __future__ import annotations
import json, os, shutil, subprocess, sys, tempfile, time
from pathlib import Path
import numpy as np

REPO = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent / "option_a_controls.json"
W2_FLINT = REPO / "campaigns/nonlinear-3d"
W2_LEAN = REPO / "campaigns/merging"
WARPX_PR = Path(os.environ.get("WARPX_PR_DIR", "warpx-pr7586"))
WARPX_STOCK = Path(os.environ.get("WARPX_STOCK_3D", "warpx.3d"))
WARPX_PATCHED = Path(os.environ.get("WARPX_PATCHED_3D", str(WARPX_PR / "build/bin/warpx.3d")))
WARPX_PY = os.environ.get("WARPX_PY", sys.executable)


def freeze_laser_eq16k() -> dict:
    sys.path.insert(0, str(W2_FLINT))
    import laser_campaign as lc
    flint_te01 = json.loads((W2_FLINT / "flint_te01_enclosures.json").read_text())
    spec = dict(name="L_eq16k_unmerged", species_mode="ep", n_peak=2.5, L=40.0,
                h=1.00, dt=0.25, N_p=16384, patches=4, init_mode="fourier_proj",
                track=True, merge_bins=0)
    with tempfile.TemporaryDirectory(prefix="optA_laser_") as td:
        rec = lc.run_single_laser(Path(td), spec, flint_te01, omp_threads=4)
    return rec


def freeze_mj_matched_ppc3() -> dict:
    sys.path.insert(0, str(W2_LEAN))
    import exp_smilei_2d_mj_weibel as mj
    from pic_common import RUNS, rel_l2
    base = json.loads((W2_LEAN / "smilei_2d_mj_results.json").read_text())
    ref = next(a for a in base["arms"] if a["tag"] == "ppc128_ref")
    bz_ref_path = RUNS / "smilei2d/ppc128_ref/bz.npy"
    if not bz_ref_path.is_file():
        mj.run_arm("ppc128_ref", 128)
    bz_ref = np.load(bz_ref_path)
    arms = []
    for s in (0, 1, 2):
        a = mj.run_arm(f"matched_ppc3_s{s}", 3, seed=s)
        bz = np.load(RUNS / f"smilei2d/matched_ppc3_s{s}/bz.npy")
        a["bz12_err"], a["bz24_err"] = rel_l2(bz[0], bz_ref[0]), rel_l2(bz[1], bz_ref[1])
        a["uelm_peak_err"] = abs(a["uelm_peak_frac"] - ref["uelm_peak_frac"]) / ref["uelm_peak_frac"]
        a["floor_dynamic_gap"] = a["eq3"]["excess_lo"] - a["floor"]["support_floor_hi"]
        arms.append(a)
    eq3s = [a["eq3"]["excess_lo"] for a in arms]
    return dict(
        arms=arms,
        mean_eq3=float(np.mean(eq3s)),
        min_eq3=float(np.min(eq3s)),
        max_eq3=float(np.max(eq3s)),
        mean_bz24_err=float(np.mean([a["bz24_err"] for a in arms])),
        mean_uelm_peak_err=float(np.mean([a["uelm_peak_err"] for a in arms])),
    )


def measure_warpx_divb(binary: Path, input_file: Path, clean_flag: int) -> dict:
    with tempfile.TemporaryDirectory(prefix="optA_wx_") as td:
        t0 = time.perf_counter()
        subprocess.run([str(binary), str(input_file),
                        f"warpx.do_initial_div_cleaning={clean_flag}"],
                       cwd=td, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        wall = time.perf_counter() - t0
        code = f"""
import json, yt, numpy as np
yt.set_log_level(40)
B_REF, H_CELL = 1704.509018, 1.5e-6
out = {{}}
for step in ("diag1000000", "diag1000004"):
    ds = yt.load("{td}/diags/" + step)
    ad = ds.covering_grid(level=0, left_edge=ds.domain_left_edge, dims=ds.domain_dimensions)
    divb = ad["boxlib", "divB"].v
    bx, by, bz = ad["boxlib", "Bx"].v, ad["boxlib", "By"].v, ad["boxlib", "Bz"].v
    interior = float(np.max(np.abs(divb[1:-1, 1:-1, 1:-1]))) * H_CELL / B_REF
    bmask = np.ones(divb.shape, dtype=bool); bmask[1:-1, 1:-1, 1:-1] = False
    bnd = float(np.max(np.abs(divb[bmask]))) * H_CELL / B_REF
    bt_wall = max(float(np.max(np.abs(bx[:, [0, -1], :]))), float(np.max(np.abs(bx[:, :, [0, -1]]))),
                  float(np.max(np.abs(by[[0, -1], :, :]))), float(np.max(np.abs(by[:, :, [0, -1]]))),
                  float(np.max(np.abs(bz[[0, -1], :, :]))), float(np.max(np.abs(bz[:, [0, -1], :])))) / B_REF
    out[step] = dict(global_max_norm=float(np.max(np.abs(divb))) * H_CELL / B_REF,
                     interior_max_norm=interior, boundary_max_norm=bnd, bt_wall_norm=bt_wall)
print(json.dumps(out))
"""
        clean_env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
        res = json.loads(subprocess.check_output([WARPX_PY, "-c", code], text=True, env=clean_env))
        res["wall_s"] = float(wall)
        return res


def freeze_warpx_pr7586() -> dict:
    tdir = WARPX_PR / "Examples/Tests/projection_div_cleaner"
    pec_in = tdir / "inputs_test_3d_projection_div_cleaner_pec_boundary"
    pmc_in = tdir / "inputs_test_3d_projection_div_cleaner_pmc_boundary"
    out = {}
    for label, exe in [("stock_26_11", WARPX_STOCK), ("patched_pr7586", WARPX_PATCHED)]:
        out[label] = {
            "pec_clean0": measure_warpx_divb(exe, pec_in, 0),
            "pec_clean1": measure_warpx_divb(exe, pec_in, 1),
            "pmc_clean0": measure_warpx_divb(exe, pmc_in, 0),
            "pmc_clean1": measure_warpx_divb(exe, pmc_in, 1),
        }
    return out


def main() -> None:
    t0 = time.perf_counter()
    data = {
        "L_eq16k_unmerged": freeze_laser_eq16k(),
        "mj_matched_ppc3": freeze_mj_matched_ppc3(),
        "warpx_pr7586_3d": freeze_warpx_pr7586(),
    }
    data["elapsed_s"] = float(time.perf_counter() - t0)
    OUT.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    l16 = data["L_eq16k_unmerged"]
    mj3 = data["mj_matched_ppc3"]
    wp = data["warpx_pr7586_3d"]
    print(f"Frozen {OUT} in {data['elapsed_s']:.1f}s")
    print("L_eq16k h4 ct=16 excess_lo:", 100 * l16["occupancy_6d"]["scores"]["raw"]["ct16_h4"]["excess_lo"],
          "abs:", 100 * l16["energy"]["laser_abs_frac_end"])
    print("MJ matched_ppc3 mean_eq3:", 100 * mj3["mean_eq3"], "range:",
          100 * mj3["min_eq3"], "-", 100 * mj3["max_eq3"], "bz24:", 100 * mj3["mean_bz24_err"])
    print("WarpX PEC clean0->clean1 stock:", wp["stock_26_11"]["pec_clean0"]["diag1000000"]["global_max_norm"],
          "->", wp["stock_26_11"]["pec_clean1"]["diag1000000"]["global_max_norm"],
          "patched:", wp["patched_pr7586"]["pec_clean1"]["diag1000000"]["global_max_norm"])
    print("WarpX PMC bt_wall stock clean1:", wp["stock_26_11"]["pmc_clean1"]["diag1000000"]["bt_wall_norm"],
          "patched clean1:", wp["patched_pr7586"]["pmc_clean1"]["diag1000000"]["bt_wall_norm"],
          "divB patched:", wp["patched_pr7586"]["pmc_clean1"]["diag1000000"]["global_max_norm"])


if __name__ == "__main__":
    main()
