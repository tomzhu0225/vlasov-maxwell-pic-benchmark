#!/usr/bin/env python3
"""Independent verifier for Slice 4: High-omega_p*T Strongly Coupled Interior Regime Stress Test.

Default mode (<10 s): verifies frozen results.json against independent continuum evaluators
(exact rational causal_window.py, direct 6-face Poynting quadrature, analytical FT check,
Lean-backed cloud_bounds.py 6D occupancy scores & marker floors, Lean source theorem audit,
and all physics/comparator assertions).
Add --run-smilei (~2 min) to re-execute all 13 live unmodified 3D Smilei v5.1 runs from scratch.
"""
import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
import numpy as np
from scipy import special

ROOT = Path(__file__).resolve().parent
REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(REPO / "phase-space-audit"))

import pilot4_physics_core as pc
import pilot4_continuum_ref as cref
import pilot4_run_campaign as rc
from cloud_bounds import assess, marker_floor

REQUIRED_LEAN_THEOREMS = {
    REPO / "lean" / "LocalizedWindow.lean": [
        "localized_cone_energy", "cone_agreement", "protected_probe",
    ],
    REPO / "lean" / "SignedExterior.lean": [
        "zero_outside", "signed_current_zero", "exterior_comparison", "counterstreams_antipodal",
    ],
    REPO / "phase-space-audit" / "PhaseOccupancy.lean": [
        "transported_observable", "initial_excess_slack", "rvm_excess_conserved",
        "mass_cap", "rvm_mass_cap", "marker_floor_sharp", "cloud_profile",
    ],
}


def verify_lean_bindings():
    """Mechanically confirm verbatim theorem names in checked .lean files and lean.json."""
    decl_re = re.compile(r"^\s*(?:theorem|def|lemma|structure|abbrev)\s+([A-Za-z0-9_']+)", re.M)
    for lean_file, req in REQUIRED_LEAN_THEOREMS.items():
        text = lean_file.read_text(encoding="utf-8")
        found = set(decl_re.findall(text))
        missing = [t for t in req if t not in found]
        if missing:
            raise AssertionError(f"Missing Lean declarations in {lean_file}: {missing}")
    receipt = json.loads((REPO / "phase-space-audit" / "measurements" / "lean.json").read_text())
    src_sha = hashlib.sha256((REPO / "phase-space-audit" / "PhaseOccupancy.lean").read_bytes()).hexdigest()
    assert receipt["source_sha256"] == src_sha, "PhaseOccupancy.lean SHA-256 mismatch with lean.json"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for thm, ax in receipt["declared_axioms"].items():
        assert set(ax).issubset(allowed), f"Unexpected axioms for {thm}: {ax}"
    bench_receipt = json.loads((REPO / "benchmark" / "results" / "reproduction" / "proof" / "result.json").read_text())
    for mod in ("SignedExterior", "LocalizedWindow"):
        mrec = bench_receipt["new_modules"][mod]
        msha = hashlib.sha256((REPO / "lean" / f"{mod}.lean").read_bytes()).hexdigest()
        assert mrec["source_sha256"] == msha, f"{mod}.lean SHA-256 mismatch with benchmark proof receipt"
        for thm, ax in mrec["named"].items():
            assert set(ax).issubset(allowed), f"Unexpected axioms for {thm}: {ax}"


def verify_analytic_ft():
    """Cross-check exact Bessel FT of (1 - r^2)^(9/2) against 128-pt Gauss-Legendre radial integral."""
    r, w = special.roots_legendre(128)
    r = 0.5 * (r + 1.0); w = 0.5 * w
    rw = w * (1.0 - r**2)**pc.NU * r**2
    rw /= rw.sum()
    for kval in (0.0, 0.5, 2.0, 10.0, 30.0):
        quad = float(np.sum(rw * np.sinc(kval * r / np.pi)))
        ana = float(pc.hat_rho(kval))
        assert abs(ana - quad) < 1e-14, f"FT mismatch at k={kval}: {ana} vs {quad}"


def verify_continuum_and_geometry(data):
    """Independently re-run exact rational causal_window.py and exact 6-face Poynting flux."""
    cw = cref.check_causal_geometry(rc.TIMES_MM)
    assert cw == data["causal_window_exact_rational"], "Causal window mismatch"
    for row in cw:
        assert row["energy"] is True, f"Box D not isolated at ct={row['light_mm']}"
        # Probes 0..3 (p_pos, p_neg, q_pos, q_neg) strictly isolated on [0, 48] mm
        assert row["probes"][:4] == [True, True, True, True]
        # Probe 4 (r_in=(32,20,10), |r_in|=39.04 mm) isolated iff ct < 19.04 mm (ct <= 16 mm)
        assert row["probes"][4] is (row["light_mm"] <= 16.0)
    # Recompute exact 6-face Poynting flux and check agreement with frozen results & spectral volume
    flux = cref.exact_six_face_flux(rc.TIMES_MM, n_s=1e12, n_space=14, n_time=12)
    for ct in rc.TIMES_MM:
        stored = data["continuum_unit_Ns1e12"]["six_face_dH_J"][str(ct)]
        assert abs(flux[ct] - stored) < 1e-12, f"6-face flux mismatch at ct={ct}"
    assert data["continuum_unit_Ns1e12"]["six_face_vs_spectral_dH48_rel_diff"] < 1e-4


def verify_results(data):
    """Verify all physical, convergence, comparator, and 6D occupancy claims."""
    meta = data["metadata"]
    assert meta["free_pulse_fraction"] == 0.0
    if pc.SMILEI_BIN.is_file():
        assert meta["smilei_sha256"] == hashlib.sha256(pc.SMILEI_BIN.read_bytes()).hexdigest()
    assert meta["deck_sha256"] == hashlib.sha256(rc.DECK.read_bytes()).hexdigest()
    runs = data["runs"]
    assert len(runs) == 13, f"Expected 13 runs, got {len(runs)}"

    # 1. Suite A: High-omega_p*T strong nonlinear interior exchange with valid exterior bounds
    a3 = runs["A3_strong_wp14p0"]
    a4 = runs["A4_extreme_wp19p8"]
    assert a3["scales"]["wp_pair_T"] > 14.0 and a3["scales"]["wp_rel_T"] > 11.5
    assert a4["scales"]["wp_pair_T"] > 19.5 and a4["scales"]["wp_rel_T"] > 16.5
    assert a3["energy_J"]["K_pp"] / a3["energy_J"]["H0"] > 0.35
    assert a3["energy_J"]["UE_max"] / a3["energy_J"]["H0"] > 0.30
    assert a4["energy_J"]["K_pp"] / a4["energy_J"]["H0"] > 0.44
    assert abs(a4["energy_J"]["dUB_end"]) / a4["energy_J"]["H0"] > 0.50
    for k in ("A1_weak_wp2p8", "A2_mid_wp8p9", "A3_strong_wp14p0", "A4_extreme_wp19p8"):
        r = runs[k]
        assert r["energy_J"]["max_abs_H_err_rel"] < 0.005, f"{k} violated 0.5% box energy"
        assert r["probes"]["p_std"]["max_Ex_rel_err"] < 0.01
        assert r["probes"]["p_std"]["max_Bz_rel_err"] < 0.01
        assert r["probes"]["q_wall"]["max_Bz_rel_err"] < 0.01
        assert r["checks"]["max_particle_loss_J"] == 0.0
        assert r["checks"]["max_abs_rho0"] < 1e-12
    # Trivial comparator check: naive global conservation (0.5%) FALSE-REJECTS accurate A3 & A4!
    assert a3["energy_J"]["naive_global_dH_over_H0"] > 0.008
    assert a4["energy_J"]["naive_global_dH_over_H0"] > 0.011
    # Verify continuum-anchored H_cont(t) = K_exact(0) + U_v_spec(0) + dH_exact(t) agrees with H_num(0)-anchored H_ref(t) within 0.003%
    uv0_unit = data["continuum_unit_Ns1e12"]["spectral_Uv_h2p5_J"]["0.0"]
    for rk, r in runs.items():
        ns = r["spec"]["N_s"]; s = ns / 1e12
        e = r["energy_J"]
        h_cont0 = 2.0 * ns * meta["k_mean"] * pc.ME * pc.C**2 + uv0_unit * (s**2)
        h_arr = r["series"]["H_J"]; h_ref = r["series"]["H_ref_J"]
        h_cont = [h_cont0 + (hr - e["H0"]) for hr in h_ref]
        err_cont = max(abs(h - hc) / hc for h, hc in zip(h_arr, h_cont))
        assert abs(err_cont - e["max_abs_H_err_rel"]) < 3e-5, f"{rk}: H_cont vs H_ref gap {abs(err_cont - e['max_abs_H_err_rel'])}"
    # Built-in Smilei Ubal comparator: passes A1..A4 (<0.5%), catches Suite B (>0.5%), yet fails to separate Suite C or Suite D
    for k in ("A1_weak_wp2p8", "A2_mid_wp8p9", "A3_strong_wp14p0", "A4_extreme_wp19p8"):
        assert runs[k]["energy_J"]["max_abs_Ubal_J"] / runs[k]["energy_J"]["H0"] < 0.005
    for k in ("B1_strong_h5_dt1", "B2_strong_h5_dt2", "B3_strong_h4_dt05", "B4_extreme_h5_dt1", "B5_extreme_h5_dt2"):
        assert runs[k]["energy_J"]["max_abs_Ubal_J"] / runs[k]["energy_J"]["H0"] > 0.005
    ubal_c1 = runs["C1_strong_L80_h4"]["energy_J"]["max_abs_Ubal_J"] / runs["C1_strong_L80_h4"]["energy_J"]["H0"]
    ubal_b3 = runs["B3_strong_h4_dt05"]["energy_J"]["max_abs_Ubal_J"] / runs["B3_strong_h4_dt05"]["energy_J"]["H0"]
    assert abs(ubal_c1 - ubal_b3) < 1e-4, "Built-in Ubal barely separates L=80 from L=160"

    # 2. Interior causal-horizon cutoff proof on A3: pre-causal matches, post-causal reverses Ex & halves Bz
    rin = a3["interior_probe_r_in"]
    pre_ex = [abs(x["Ex_num_V_m"] - x["Ex_ref_V_m"]) for x in rin if x["ct_mm"] <= 16.0]
    post48 = rin[-1]
    assert max(pre_ex) / abs(rin[4]["Ex_ref_V_m"]) < 0.05
    assert post48["Ex_num_V_m"] > 0 and post48["Ex_ref_V_m"] < 0, "Expected Ex sign reversal post-causal"
    assert post48["Bz_num_T"] < 0.55 * post48["Bz_ref_T"], "Expected >45% nonlinear Bz depletion post-causal"

    # 3. Suite B: Under-resolved coarse runs violate 0.5% box energy while exterior probes pass; Richardson converges
    for bad_k in ("B2_strong_h5_dt2", "B5_extreme_h5_dt2"):
        r = runs[bad_k]
        assert r["energy_J"]["max_abs_H_err_rel"] > 0.005, f"{bad_k} should violate 0.5% energy"
        assert r["probes"]["p_std"]["max_Ex_rel_err"] < 0.03
        assert r["probes"]["p_std"]["max_Bz_rel_err"] < 0.03
    assert data["richardson"]["strong_wp14p0"]["err_richardson_rel_H0"] < 5e-4
    assert data["richardson"]["extreme_wp19p8"]["err_richardson_rel_H0"] < 5e-4

    # 4. Suite C: Compact L=80 mm box passes 0.5% energy while failing near-wall Bz probe (>3%)
    c1 = runs["C1_strong_L80_h4"]
    b3 = runs["B3_strong_h4_dt05"]
    assert c1["energy_J"]["max_abs_H_err_rel"] < 0.005
    assert c1["probes"]["q_wall"]["max_Bz_rel_err"] > 0.03
    assert b3["probes"]["q_wall"]["max_Bz_rel_err"] < 0.005

    # 5. Suite D: Re-score all 6D histograms independently via Lean-backed cloud_bounds.py
    expected_floors = {2: 208, 4: 13296, 6: 151441}
    for h_bin, exp_n in expected_floors.items():
        assert marker_floor(h_bin, F(1, 200)) == exp_n
    for rk, npart, expect_h4_flag in [("D1_track_8k", 8192, True),
                                      ("D2_track_32k", 32768, True),
                                      ("D3_track_131k", 131072, False)]:
        occ = runs[rk]["occupancy_6d"]
        assert all(c["strictly_inside"] for c in occ["containment"]), f"Causal containment failed in {rk}"
        for mode in ("raw", "sync"):
            for key, hist in occ["histograms"][mode].items():
                h_bin = int(key.split("_h")[1])
                re_score = assess(hist, npart, h_bin)
                assert re_score == occ["scores"][mode][key], f"6D score mismatch {rk} {mode} {key}"
        for mode in ("raw", "sync"):
            h2_fl = any(occ["scores"][mode][f"ct{t}_h2"]["flagged"] for t in (0, 12, 24, 36, 48))
            h4_fl = any(occ["scores"][mode][f"ct{t}_h4"]["flagged"] for t in (0, 12, 24, 36, 48))
            h6_fl = any(occ["scores"][mode][f"ct{t}_h6"]["flagged"] for t in (0, 12, 24, 36, 48))
            assert (not h2_fl) and (h4_fl is expect_h4_flag) and h6_fl


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--results", type=Path, default=ROOT / "pilot4_results.json")
    ap.add_argument("--run-smilei", action="store_true", help="Re-execute all 13 live 3D Smilei runs")
    ap.add_argument("--threads", type=int, default=4)
    a = ap.parse_args()
    verify_lean_bindings()
    verify_analytic_ft()
    if a.run_smilei:
        with tempfile.TemporaryDirectory(prefix="pilot4_replay_") as tmp:
            fresh = Path(tmp) / "fresh_results.json"
            data = rc.run_campaign(Path(tmp) / "work", fresh, omp_threads=a.threads)
    else:
        data = json.loads(a.results.read_text())
    verify_continuum_and_geometry(data)
    verify_results(data)
    print("PASS: Verified Lean bindings, analytic FT, exact rational causal windows, 6-face vs spectral flux,")
    print("      all 13 high-omega_p*T 3D Smilei runs, Richardson convergence, L=80 truncation, and 6D occupancy.")


if __name__ == "__main__":
    main()
