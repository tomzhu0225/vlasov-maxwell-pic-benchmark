#!/usr/bin/env python3
"""Run patched WarpX PR #7586 (50fbac964) and stock WarpX on the exact Defect C (pec_compat) profile."""
import json, os, subprocess, sys, tempfile, threading, time
from pathlib import Path

C = 299792458.0
ME = 9.1093837015e-31
QE = 1.602176634e-19
ELL0 = 1e-6
B_R = ME * (C / ELL0) / QE

WARPX_PY = os.environ.get("WARPX_PY", sys.executable)
BINS = {
    "stock_26_07_3d": os.environ.get("WARPX_STOCK_26_07_3D", "warpx.3d"),
    "stock_26_11_3d": os.environ.get("WARPX_STOCK_26_11_3D", "warpx.3d"),
    "patched_pr7586_3d": os.environ.get("WARPX_PATCHED_3D", "warpx.3d"),
    "stock_26_07_2d": os.environ.get("WARPX_STOCK_26_07_2D", "warpx.2d"),
    "patched_pr7586_2d": os.environ.get("WARPX_PATCHED_2D", "warpx.2d"),
}


def run_blocking(cmd, cwd, env, watchdog_s=120.0):
    t0 = time.perf_counter()
    proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    expired = False
    def _kill():
        nonlocal expired
        expired = True
        proc.kill()
    timer = threading.Timer(watchdog_s, _kill)
    timer.start()
    try:
        out, _ = proc.communicate()
    finally:
        timer.cancel()
    wt = time.perf_counter() - t0
    if expired:
        raise TimeoutError(f"Watchdog expired: {cmd}")
    return proc.returncode, out, wt


def run_defect_c_plotfile(binpath, dims, bc, clean, rtol=None):
    L_m, h_m = 12e-6, 1.5e-6
    n_str = " ".join(["16"] * dims)
    lo_str = " ".join([f"{-L_m:.12e}"] * dims)
    hi_str = " ".join([f"{L_m:.12e}"] * dims)
    bc_str = " ".join([bc] * dims)
    if dims == 3:
        bx = f"{B_R:.12e} * sin(pi*x/{L_m:.12e}) * cos(pi*y/{L_m:.12e}) * cos(pi*z/{L_m:.12e})"
        by = f"{0.5*B_R:.12e} * cos(pi*x/{L_m:.12e}) * sin(pi*y/{L_m:.12e}) * cos(pi*z/{L_m:.12e})"
        bz = "0.0"
    else:
        bx = f"{B_R:.12e} * sin(pi*x/{L_m:.12e}) * cos(pi*z/{L_m:.12e})"
        by = "0.0"
        bz = f"{0.5*B_R:.12e} * cos(pi*x/{L_m:.12e}) * sin(pi*z/{L_m:.12e})"
    rtol_line = f"warpx.projection_div_cleaner.rtol = {rtol}" if rtol else ""
    txt = f"""
max_step = 4
amr.n_cell = {n_str}
amr.max_level = 0
amr.max_grid_size = 64
geometry.dims = {dims}
geometry.prob_lo = {lo_str}
geometry.prob_hi = {hi_str}
boundary.field_lo = {bc_str}
boundary.field_hi = {bc_str}
warpx.const_dt = {0.25*ELL0/C:.12e}
warpx.use_filter = 0
warpx.do_initial_div_cleaning = {clean}
{rtol_line}
warpx.B_ext_grid_init_style = parse_B_ext_grid_function
warpx.Bx_external_grid_function(x,y,z) = "{bx}"
warpx.By_external_grid_function(x,y,z) = "{by}"
warpx.Bz_external_grid_function(x,y,z) = "{bz}"
diagnostics.diags_names = diag1
diag1.intervals = 4
diag1.diag_type = Full
diag1.fields_to_plot = Bx By Bz divB
diag1.format = plotfile
"""
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    with tempfile.TemporaryDirectory(prefix="pec_compat_") as td:
        d = Path(td)
        (d / "inputs").write_text(txt)
        rc, out, wt = run_blocking([binpath, "inputs"], d, env)
        if rc != 0:
            return {"error": out[-500:], "rc": rc}
        code = f"""
import json, yt, numpy as np
yt.set_log_level(40)
B_R, H_M = {B_R!r}, {h_m!r}
out = {{}}
for step in ("diag1000000", "diag1000004"):
    ds = yt.load("{td}/diags/" + step)
    ad = ds.covering_grid(level=0, left_edge=ds.domain_left_edge, dims=ds.domain_dimensions)
    divb = ad["boxlib", "divB"].v
    if {dims} == 2:
        divb = divb[:, :, 0]
    scaled = np.abs(divb) * (H_M / B_R)
    sl = tuple(slice(1, -1) for _ in range(scaled.ndim))
    bmask = np.ones_like(scaled, dtype=bool); bmask[sl] = False
    bx = ad["boxlib", "Bx"].v; by = ad["boxlib", "By"].v; bz = ad["boxlib", "Bz"].v
    max_b = float(max(np.max(np.abs(bx)), np.max(np.abs(by)), np.max(np.abs(bz))) / B_R)
    out[step] = dict(
        global_max=float(np.max(scaled)),
        interior_max=float(np.max(scaled[sl])),
        boundary_max=float(np.max(scaled[bmask])),
        max_b_norm=max_b,
    )
print(json.dumps(out))
"""
        clean_env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
        rc2, out2, _ = run_blocking([WARPX_PY, "-c", code], d, clean_env)
        if rc2 != 0:
            return {"error": out2[-500:], "rc": rc2}
        res = json.loads(out2.strip().splitlines()[-1])
        res["wall_s"] = wt
        return res


def main():
    results = {}
    cases = [
        ("stock_26_11_3d_c0", BINS["stock_26_11_3d"], 3, "pec", 0, None),
        ("stock_26_11_3d_c1", BINS["stock_26_11_3d"], 3, "pec", 1, None),
        ("patched_pr7586_3d_c0", BINS["patched_pr7586_3d"], 3, "pec", 0, None),
        ("patched_pr7586_3d_c1_default", BINS["patched_pr7586_3d"], 3, "pec", 1, None),
        ("patched_pr7586_3d_c1_rtol5e12", BINS["patched_pr7586_3d"], 3, "pec", 1, "5e-12"),
        ("stock_26_07_2d_c0", BINS["stock_26_07_2d"], 2, "pec", 0, None),
        ("stock_26_07_2d_c1", BINS["stock_26_07_2d"], 2, "pec", 1, None),
        ("patched_pr7586_2d_c0", BINS["patched_pr7586_2d"], 2, "pec", 0, None),
        ("patched_pr7586_2d_c1_default", BINS["patched_pr7586_2d"], 2, "pec", 1, None),
    ]
    for name, b, dims, bc, c, rtol in cases:
        results[name] = run_defect_c_plotfile(b, dims, bc, c, rtol=rtol)
        r = results[name]
        if "error" in r:
            print(f"{name}: ERROR {r['error'][:200]}")
        else:
            t0, t4 = r["diag1000000"], r["diag1000004"]
            print(f"{name:30s} | t0 glob={t0['global_max']:.4e} int={t0['interior_max']:.4e} bnd={t0['boundary_max']:.4e} | t4 glob={t4['global_max']:.4e} | maxB={t0['max_b_norm']:.4f}")
    out_path = Path(__file__).resolve().parent / "pec_compat_patched_results.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n")
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
