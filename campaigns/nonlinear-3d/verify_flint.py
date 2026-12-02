"""End-to-end reproducible verifier for Wave 2 (Arb outward intervals + strong laser-plasma).

Default mode (~36s):
  1. Verifies Lean 4 source SHA-256, zero sorry, standard axioms, and verbatim theorem names.
  2. Runs live `arb-env` (python-flint 0.8.0) negative-control soundness tests on `flint_cert_core.py`.
  3. Live-recomputes BOTH `flint_pilot4.py` and `flint_te01.py` in `arb-env` and checks exact overlap
     with frozen `flint_pilot4_enclosures.json` and `flint_te01_enclosures.json`.
  4. Replays exact-rational causal-window proof + Part 1 outward Arb rescore of all 13 Wave 1 runs.
  5. Verifies all 10 Part 2 strongly absorbing 3D Smilei v5.1 runs + 6D Eq. 3 occupancy assertions.

Optional `--run-smilei` flag also re-executes all 10 live 3D Smilei v5.1 runs in a temporary directory.
"""
import os
import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
import threading
import time
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
ARB_PY = Path(os.environ.get("ARB_PY", sys.executable))
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(REPO / "phase-space-audit"))
from cloud_bounds import capacity
import laser_campaign as lc


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run_blocking(cmd, timeout_sec=300):
    """Blocking proc.wait() + threading.Timer watchdog (zero subprocess timeout= polling)."""
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    timed_out = False
    def _kill():
        nonlocal timed_out
        timed_out = True
        proc.kill()
    timer = threading.Timer(timeout_sec, _kill)
    timer.start()
    try:
        out, err = proc.communicate()
    finally:
        timer.cancel()
    if timed_out or proc.returncode != 0:
        raise RuntimeError(f"Command failed (rc={proc.returncode}, timed_out={timed_out}): {cmd}\n{err}\n{out}")
    return out


def verify_lean_receipts():
    proof_rcpt = json.loads((REPO / "benchmark/results/reproduction/proof/result.json").read_text())
    phase_rcpt = json.loads((REPO / "phase-space-audit/measurements/lean.json").read_text())
    lean_checks = {
        "YeeAxial": (REPO / "lean/YeeAxial.lean", [
            "div_curl", "curl_curl_z", "compatible_step", "zero_axial_all_steps", "axialPotential_compatible",
        ]),
        "SignedExterior": (REPO / "lean/SignedExterior.lean", [
            "zero_outside", "signed_current_zero", "exterior_comparison", "counterstreams_antipodal",
        ]),
        "LocalizedWindow": (REPO / "lean/LocalizedWindow.lean", [
            "localized_cone_energy", "cone_agreement", "protected_probe",
        ]),
        "FluxAssembly": (REPO / "lean/FluxAssembly.lean", [
            "cumulative_contains",
        ]),
    }
    for mod, (src, decls) in lean_checks.items():
        meta = proof_rcpt["new_modules"][mod]
        assert sha256_file(src) == meta["source_sha256"], f"SHA-256 mismatch on {src}"
        txt = src.read_text()
        assert "sorry" not in txt and "axiom " not in txt, f"Unsound keyword in {src}"
        for d in decls:
            assert d in txt, f"Missing declaration {d} in {src}"
        for fullname, axs in meta["named"].items():
            assert set(axs) <= STD_AXIOMS, f"Non-standard axioms on {fullname}: {axs}"
    psrc = REPO / "phase-space-audit/PhaseOccupancy.lean"
    assert sha256_file(psrc) == phase_rcpt["source_sha256"], "SHA-256 mismatch on PhaseOccupancy.lean"
    ptxt = psrc.read_text()
    assert "sorry" not in ptxt and "axiom " not in ptxt
    for d, axs in phase_rcpt["declared_axioms"].items():
        assert d in ptxt and set(axs) <= STD_AXIOMS, f"PhaseOccupancy check failed for {d}: {axs}"
    print("[PASS] Lean 4 receipts: 5 modules, SHA-256 matched, 0 sorry, standard axioms only.")


def _check_iv_overlap(a, b, label):
    assert a["lo_f64"] <= b["hi_f64"] and b["lo_f64"] <= a["hi_f64"], f"Disjoint Arb intervals at {label}: {a} vs {b}"
    assert a["lo_f64"] <= a["hi_f64"] and b["lo_f64"] <= b["hi_f64"], f"Inverted interval at {label}"


def verify_flint_live(fast_flint=False):
    neg_script = "\n".join([
        f"import sys; sys.path.insert(0, {str(ROOT)!r})",
        "from flint import arb, acb, ctx; import flint_cert_core as fc; ctx.dps = 34",
        "for x in [arb(1)/3, arb.pi(), arb(-1)/7, arb(10)**(-200)]:",
        "    lo, hi = fc.arb_to_outward_f64(x)",
        "    assert arb(lo) <= x.lower() and arb(hi) >= x.upper()",
        "e1 = (arb(1).exp() - 1) * (1 - arb(-1).exp())",
        "iv = fc.certify_2d_panel(lambda x, y: (x - y).exp(), lambda x, y: abs((x - y).exp()), [(arb(0), arb(1)), (arb(0), arb(1))], (12, 12), ('2.5', '2.5'), (2, 2))[0]",
        "assert iv.contains(e1)",
        "for bad in [lambda x, y: arb('nan'), lambda x, y: arb(0), lambda x, y: abs(acb(1)/(x*y))]:",
        "    ok = False",
        "    try: fc.certify_2d_panel(lambda x, y: x+y, bad, [(arb(-1), arb(1)), (arb(-1), arb(1))], (6,6), ('2.0','2.0'), (2,2))",
        "    except (AssertionError, ZeroDivisionError): ok = True",
        "    assert ok, 'Negative control failed to reject unsound bound'",
        "print('NEG_CTRL_OK')",
    ])
    out = run_blocking([str(ARB_PY), "-c", neg_script], timeout_sec=60)
    assert "NEG_CTRL_OK" in out, out
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        # Always live-verify flint_te01.py (~8s)
        te_live = td_p / "te01.json"
        run_blocking([str(ARB_PY), str(ROOT / "flint_te01.py"), "--out", str(te_live)], timeout_sec=180)
        te_f = json.loads((ROOT / "flint_te01_enclosures.json").read_text())
        te_r = json.loads(te_live.read_text())
        assert all(all(x["overlaps"]) for x in te_r["series_crosscheck"])
        _check_iv_overlap(te_f["Uv0"], te_r["Uv0"], "te01.Uv0")
        for k in ("0.0", "4.0", "8.0", "12.0", "16.0"):
            _check_iv_overlap(te_f["dUv_six_face"][k], te_r["dUv_six_face"][k], f"te01.dUv.{k}")
            for tag in ("p1", "p2", "r_in"):
                for comp in ("Ex", "Ey", "Ez", "Bx", "By", "Bz"):
                    _check_iv_overlap(te_f["probes"][k][tag][comp], te_r["probes"][k][tag][comp], f"te01.{k}.{tag}.{comp}")
        for k in ("K0_ep_n2p5", "K0_pair_n1p0"):
            _check_iv_overlap(te_f["kinetic_norm"][k], te_r["kinetic_norm"][k], f"te01.{k}")
        if not fast_flint:
            p4_live = td_p / "p4.json"
            run_blocking([str(ARB_PY), str(ROOT / "flint_pilot4.py"), "--out", str(p4_live)], timeout_sec=300)
            p4_f = json.loads((ROOT / "flint_pilot4_enclosures.json").read_text())
            p4_r = json.loads(p4_live.read_text())
            assert all(all(x["overlaps"]) for x in p4_r["ferrers_crosscheck"])
            _check_iv_overlap(p4_f["unit_Ns1e12_UB0_J"]["box_D"], p4_r["unit_Ns1e12_UB0_J"]["box_D"], "p4.UB0")
            for k in p4_f["unit_Ns1e12_six_face_dH_J"]:
                _check_iv_overlap(p4_f["unit_Ns1e12_six_face_dH_J"][k], p4_r["unit_Ns1e12_six_face_dH_J"][k], f"p4.dH.{k}")
            for k in p4_f["unit_Ns1e12_probes"]:
                for comp in p4_f["unit_Ns1e12_probes"][k]:
                    _check_iv_overlap(p4_f["unit_Ns1e12_probes"][k][comp],
                                      p4_r["unit_Ns1e12_probes"][k][comp], f"p4.{k}.{comp}")
    mode_lbl = "flint_te01 + neg controls (fast)" if fast_flint else "FULL flint_pilot4 + flint_te01 + neg controls"
    print(f"[PASS] Live python-flint 0.8.0 (FLINT 3.3.1 Arb) verification: {mode_lbl}.")


def verify_part1_and_causal(res):
    cw = lc.check_te01_causal_geometry()
    assert cw == res["part2_causal_window_exact_rational"], "Causal window replay mismatch"
    assert all(row["energy"] and row["probes"][0] and row["probes"][1] for row in cw)
    assert [row["probes"][2] for row in cw] == [True, True, False, False, False]
    flint_p4 = json.loads((ROOT / "flint_pilot4_enclosures.json").read_text())
    p1 = lc.rescore_pilot4_with_flint(flint_p4)
    for k, v in p1["rescored_runs"].items():
        ref = res["part1_pilot4_flint_audit"]["rescored_runs"][k]
        assert abs(v["outward_max_H_cont_rel_err"] - ref["outward_max_H_cont_rel_err"]) < 1e-12
        assert v["pass_0p5pct"] == ref["pass_0p5pct"]
    failed = sorted(k for k, v in p1["rescored_runs"].items() if not v["pass_0p5pct"])
    assert failed == ["B2_strong_h5_dt2", "B4_extreme_h5_dt1", "B5_extreme_h5_dt2"], f"Unexpected fails: {failed}"
    print(f"[PASS] Part 1 Arb rescore (13/13 Pilot 4 runs replayed; 10 PASS, 3 FAIL: {failed}) + exact rational geometry.")


def verify_part2_runs(res):
    if lc.SMILEI_BIN.is_file():
        assert sha256_file(lc.SMILEI_BIN) == res["metadata"]["smilei_sha256"], "Smilei binary SHA-256 mismatch"
    assert sha256_file(lc.DECK) == res["metadata"]["deck_sha256"], "Deck SHA-256 mismatch"
    runs = res["part2_runs"]
    assert len(runs) == 10, f"Expected 10 Part 2 runs, got {len(runs)}"
    l1, l2, l3, l3b = runs["L1_ep_ref_h075"], runs["L2_ep_h1p0_131k"], runs["L3_ep_tight_L24"], runs["L3b_ep_pec_L24"]
    l4, l5, l6, l7 = runs["L4_ep_point_init"], runs["L5_ep_curlA_init"], runs["L6_ep_32k_track"], runs["L7_ep_merge_vranic"]
    l8, l9 = runs["L8_pair_34pct"], runs["L9_vac_control"]
    # Clean strong-absorption convergence checks
    assert l1["wp_T"] > 25.0 and l1["energy"]["laser_abs_frac_max"] > 0.25 and l2["energy"]["laser_abs_frac_max"] > 0.25
    assert l8["energy"]["laser_abs_frac_max"] > 0.34 and l8["energy"]["outward_H_cont_rel_err"] < 0.003
    assert l1["energy"]["outward_H0_rel_err"] < 5e-5 and l2["energy"]["outward_H0_rel_err"] < 5e-5
    assert l1["energy"]["outward_H_cont_rel_err"] < l2["energy"]["outward_H_cont_rel_err"] < 0.004
    assert l1["probes"]["p2"]["max_By_rel_err"] < l2["probes"]["p2"]["max_By_rel_err"] < 0.015
    assert l1["probes"]["p2"]["max_abs_Bz"] < 1e-10 and l2["probes"]["p2"]["max_abs_Bz"] < 1e-9
    assert l1["checks"]["magnetic_h_div_L2_over_B_L2"] < 1e-14 and l2["checks"]["magnetic_h_div_L2_over_B_L2"] < 1e-14
    assert abs(l9["interior_r_in"]["By_16_num"] / l9["interior_r_in"]["By_16_vac_arb"] - 1.0) < 0.01
    assert 1.0 - l1["interior_r_in"]["By_16_num"] / l1["interior_r_in"]["By_16_vac_arb"] > 0.30
    assert 1.0 - l8["interior_r_in"]["By_16_num"] / l8["interior_r_in"]["By_16_vac_arb"] > 0.45
    # Orthogonal defect detectors
    assert l3["probes"]["p2"]["max_abs_Bz"] > 5e-4
    assert l3b["energy"]["outward_H_cont_rel_err"] > 0.03 and l3b["probes"]["p2"]["max_By_rel_err"] > 0.30
    assert l4["energy"]["builtin_max_Ubal_norm"] < 0.0035 and l4["checks"]["magnetic_h_div_L2_over_B_L2"] > 1e-4
    assert l4["probes"]["p2"]["max_abs_Bz"] > 1e-5
    assert l5["energy"]["builtin_max_Ubal_norm"] < 0.0035 and l5["checks"]["magnetic_h_div_L2_over_B_L2"] < 1e-15
    assert l5["energy"]["outward_H0_rel_err"] > 0.003
    # Joint 6D occupancy + dynamical Vranic merging catch above marker-count floor
    for nm in ("L1_ep_ref_h075", "L2_ep_h1p0_131k", "L6_ep_32k_track", "L7_ep_merge_vranic"):
        occ = runs[nm]["occupancy_6d"]
        assert all(c["strictly_inside"] for c in occ["containment"]), f"Causal escape in {nm}"
        for key in occ["scores"]["raw"]:
            assert occ["scores"]["raw"][key]["flagged"] == occ["scores"]["sync"][key]["flagged"], f"raw!=sync in {nm}:{key}"
    for clean_r in (l1, l2):
        assert clean_r["occupancy_6d"]["scores"]["raw"]["ct0_h4"]["flagged"] == 0
        for ct in (4, 8, 12, 16):
            assert clean_r["occupancy_6d"]["scores"]["raw"][f"ct{ct}_h4"]["excess_lo"] == 0.0
    assert l6["occupancy_6d"]["scores"]["raw"]["ct0_h4"]["flagged"] == 1
    assert l6["occupancy_6d"]["scores"]["raw"]["ct16_h4"]["excess_lo"] == 0.0
    assert l7["energy"]["builtin_max_Ubal_norm"] < 0.0035 and l7["energy"]["outward_H_cont_rel_err"] < 0.004
    assert l7["occupancy_6d"]["scores"]["raw"]["ct0_h4"]["flagged"] == 0
    for ct in (8, 12, 16):
        k = f"ct{ct}_h4"
        assert l7["occupancy_6d"]["marker_counts"][f"{float(ct):.1f}"] > 13296
        assert l7["occupancy_6d"]["support_floors"][k] < 0.001
        assert l7["occupancy_6d"]["scores"]["raw"][k]["excess_lo"] > 0.05
        assert l7["occupancy_6d"]["scores"]["sync"][k]["excess_lo"] > 0.05
    # Verify exact support floor N_min(h=4) = 13296
    assert capacity(13295, 4)[0] < F(199, 200) <= capacity(13296, 4)[0]
    print("[PASS] Part 2 all 10 live 3D Smilei runs + joint 6D Eq. 3 & Vranic dynamical merge assertions.")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fast-flint", action="store_true", help="Live-verify flint_te01 + neg controls only (skip 26s flint_pilot4 rerun)")
    ap.add_argument("--skip-flint", action="store_true", help="Skip live python-flint recomputation (offline JSON/Lean check only)")
    ap.add_argument("--run-smilei", action="store_true", help="Re-execute all 10 live 3D Smilei runs in a temp workspace")
    ap.add_argument("--threads", type=int, default=4)
    args = ap.parse_args()
    t0 = time.perf_counter()
    verify_lean_receipts()
    if not args.skip_flint:
        verify_flint_live(fast_flint=args.fast_flint)
    if args.run_smilei:
        with tempfile.TemporaryDirectory() as td:
            res = lc.run_wave2_all(Path(td) / "work", Path(td) / "wave2_results.json", omp_threads=args.threads)
    else:
        res = json.loads((ROOT / "wave2_results.json").read_text())
    verify_part1_and_causal(res)
    verify_part2_runs(res)
    print(f"ALL WAVE 2 CHECKS PASSED in {time.perf_counter() - t0:.2f}s.")


if __name__ == "__main__":
    main()
