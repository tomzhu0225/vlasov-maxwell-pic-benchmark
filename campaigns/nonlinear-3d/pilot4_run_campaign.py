"""Run the complete 13-run 3D Smilei v5.1 high-omega_p*T stress-test campaign."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys
import time
import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import pilot4_physics_core as pc
import pilot4_continuum_ref as cref

GUARD = 6
TIMES_MM = [float(t) for t in range(0, 49, 4)]
DECK = ROOT / "pilot4_smilei_deck.py"


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run_single(work_root, spec, unit_b_cache, flux_unit, probes_unit, omp_threads=4):
    name, ns, L, h, dt, npart, patches, track = (
        spec["name"], spec["N_s"], spec["L"], spec["h"], spec["dt"],
        spec["N_p"], spec["patches"], spec["track"],
    )
    key = (L, h)
    if key not in unit_b_cache:
        unit_b_cache[key] = pc.vico_e_aniso_shifted(L, h, GUARD, 1e12, workers=4)
    b_src, in_src = unit_b_cache[key]
    s = ns / 1e12
    rdir = work_root / name
    if rdir.exists():
        shutil.rmtree(rdir)
    rdir.mkdir(parents=True)
    for bname, arr in b_src.items():
        np.save(rdir / f"{bname}.npy", arr * s)
    parts = pc.load_pair_particles(L, dt, ns, npart, seed=731,
                                   inner_table=(in_src[0], in_src[1], in_src[2] * s))
    np.savez(rdir / "particles.npz", **parts)
    cfg = dict(h=h, dt=dt, L=L, cT=48.0, guard=GUARD, Bunit_T=pc.BUNIT, patches=patches,
               diag_dt=4.0, seed=731, probes_mm=pc.PROBES.tolist(),
               track_particles=track, track_dt=12.0)
    (rdir / "input.json").write_text(json.dumps(cfg, indent=2) + "\n")
    wall = pc.run_smilei_blocking(rdir, DECK, timeout_sec=300, omp_threads=omp_threads)
    rows, checks = pc.reduce_smilei_run(rdir)
    extra = cref.extract_extra_probes(rdir, TIMES_MM, h, dt)
    sc = pc.read_scalars(rdir / "scalars.txt")
    ubal_J = sc["Ubal"] * pc.JUNIT
    # Assemble exact metrics against continuum references
    K = np.array([r["K_J"] for r in rows])
    UE = np.array([r["U_E_J"] for r in rows])
    UB = np.array([r["U_B_J"] for r in rows])
    UD = np.array([r["U_D_J"] for r in rows])
    H = np.array([r["H_J"] for r in rows])
    H0 = float(H[0])
    dH_ref = np.array([flux_unit[t] * (s**2) for t in TIMES_MM])
    H_ref = H0 + dH_ref
    H_rel_err_series = np.abs(H - H_ref) / H_ref
    wp_pair = float(np.sqrt(2.0 * ns / pc.VOL_EFF * pc.QE**2 / (pc.EPS * pc.ME)))
    T_s = 48.0 * pc.LENGTH / pc.C
    wp_pair_T = wp_pair * T_s
    wp_e_T = wp_pair_T / np.sqrt(2.0)
    wp_rel_T = wp_pair_T / np.sqrt(pc.G_MEAN)
    de_mm = float(pc.C / wp_pair * 1e3)
    # Probe errors normalized to peak reference magnitude on [0, 48] mm
    probe_metrics = {}
    for pgrp, tags in [("p_std", ["p_pos", "p_neg"]), ("q_wall", ["q_pos", "q_neg"])]:
        ex_pk = max(abs(probes_unit[t][f"Ex_{tags[0]}_V_m"] * s) for t in TIMES_MM)
        bz_pk = max(abs(probes_unit[t][f"Bz_{tags[0]}_T"] * s) for t in TIMES_MM)
        ex_errs, bz_errs = [], []
        for r in rows:
            t = r["light_mm"]
            for idx_t, tag in enumerate(tags):
                if pgrp == "p_std":
                    ex_v = r["Ex_pos_V_m" if idx_t == 0 else "Ex_neg_V_m"]
                    bz_v = r["Bz_pos_T" if idx_t == 0 else "Bz_neg_T"]
                else:
                    ex_v = extra[t][f"Ex_{tag}_V_m"]
                    bz_v = extra[t][f"Bz_{tag}_T"]
                ex_errs.append(abs(ex_v - probes_unit[t][f"Ex_{tag}_V_m"] * s) / ex_pk)
                bz_errs.append(abs(bz_v - probes_unit[t][f"Bz_{tag}_T"] * s) / bz_pk)
        probe_metrics[pgrp] = dict(max_Ex_rel_err=float(max(ex_errs)), max_Bz_rel_err=float(max(bz_errs)))
    rec = dict(
        spec=spec, wall_seconds=float(wall),
        scales=dict(wp_pair_T=wp_pair_T, wp_e_T=wp_e_T, wp_rel_T=wp_rel_T,
                    d_e_mm=de_mm, R_over_de=20.0 / de_mm, h_over_de=h / de_mm,
                    wp_pair_dt=wp_pair * (dt * pc.LENGTH / pc.C)),
        energy_J=dict(
            H0=H0, K0=float(K[0]), UE0=float(UE[0]), UB0=float(UB[0]),
            K_min=float(K.min()), K_max=float(K.max()), K_end=float(K[-1]),
            K_pp=float(K.max() - K.min()), max_abs_dK=float(np.max(np.abs(K - K[0]))),
            UE_max=float(UE.max()), UB_end=float(UB[-1]), dUB_end=float(UB[-1] - UB[0]),
            UD_pp=float(UD.max() - UD.min()),
            dH_exact=float(dH_ref[-1]), dH_num=float(H[-1] - H0),
            max_abs_H_err_rel=float(np.max(H_rel_err_series)),
            max_upward_H_drift_rel=float(np.max((H - H0) / H0)),
            dH_rel_err=float(abs((H[-1] - H0) - dH_ref[-1]) / abs(dH_ref[-1])),
            naive_global_dH_over_H0=float(abs(H[-1] - H0) / H0),
            max_abs_Ubal_J=float(np.max(np.abs(ubal_J))),
            Ubal_end_J=float(ubal_J[int(round(48.0 / dt))]),
        ),
        probes=probe_metrics,
        checks=checks,
        series=dict(ct_mm=TIMES_MM, K_J=K.tolist(), UE_J=UE.tolist(), UB_J=UB.tolist(),
                    H_J=H.tolist(), H_ref_J=H_ref.tolist()),
    )
    if spec.get("save_interior_probe", False):
        rec["interior_probe_r_in"] = [
            dict(ct_mm=t, Ex_num_V_m=extra[t]["Ex_r_in_V_m"], Ex_ref_V_m=probes_unit[t]["Ex_r_in_V_m"] * s,
                 Bz_num_T=extra[t]["Bz_r_in_T"], Bz_ref_T=probes_unit[t]["Bz_r_in_T"] * s)
            for t in TIMES_MM
        ]
    if track:
        rec["occupancy_6d"] = cref.score_6d_tracking(rdir, L, dt, npart)
    print(f"[DONE] {name:20s} wall={wall:5.2f}s wpT={wp_pair_T:5.2f} Kpp/H0={100*rec['energy_J']['K_pp']/H0:5.2f}% "
          f"UEmax/H0={100*rec['energy_J']['UE_max']/H0:5.2f}% H_err={100*rec['energy_J']['max_abs_H_err_rel']:.3f}% "
          f"qBz={100*probe_metrics['q_wall']['max_Bz_rel_err']:.2f}%", flush=True)
    return rec


CAMPAIGN_SPECS = [
    # Suite A: Coupling strength sweep (wp_pair*T = 2.81 -> 19.84, 0% vacuum pulse)
    dict(name="A1_weak_wp2p8",    suite="A", N_s=1.0e11, L=160.0, h=2.5, dt=0.25, N_p=32768,  patches=4, track=False),
    dict(name="A2_mid_wp8p9",     suite="A", N_s=1.0e12, L=160.0, h=2.5, dt=0.25, N_p=32768,  patches=4, track=False),
    dict(name="A3_strong_wp14p0", suite="A", N_s=2.5e12, L=160.0, h=2.5, dt=0.25, N_p=32768,  patches=4, track=False, save_interior_probe=True),
    dict(name="A4_extreme_wp19p8",suite="A", N_s=5.0e12, L=160.0, h=2.5, dt=0.25, N_p=32768,  patches=4, track=False),
    # Suite B: Resolution convergence & under-resolved breakdown audit
    dict(name="B1_strong_h5_dt1", suite="B", N_s=2.5e12, L=160.0, h=5.0, dt=1.0,  N_p=32768,  patches=4, track=False),
    dict(name="B2_strong_h5_dt2", suite="B", N_s=2.5e12, L=160.0, h=5.0, dt=2.0,  N_p=32768,  patches=4, track=False),
    dict(name="B3_strong_h4_dt05",suite="B", N_s=2.5e12, L=160.0, h=4.0, dt=0.5,  N_p=32768,  patches=4, track=False),
    dict(name="B4_extreme_h5_dt1",suite="B", N_s=5.0e12, L=160.0, h=5.0, dt=1.0,  N_p=32768,  patches=4, track=False),
    dict(name="B5_extreme_h5_dt2",suite="B", N_s=5.0e12, L=160.0, h=5.0, dt=2.0,  N_p=32768,  patches=4, track=False),
    # Suite C: Compact-domain L=80 mm truncation audit at wp_pair*T=14.03
    dict(name="C1_strong_L80_h4", suite="C", N_s=2.5e12, L=80.0,  h=4.0, dt=0.5,  N_p=32768,  patches=2, track=False),
    # Suite D: Simultaneous 6D phase-space concentration audit at wp_pair*T=14.03
    dict(name="D1_track_8k",      suite="D", N_s=2.5e12, L=160.0, h=4.0, dt=0.5,  N_p=8192,   patches=4, track=True),
    dict(name="D2_track_32k",     suite="D", N_s=2.5e12, L=160.0, h=4.0, dt=0.5,  N_p=32768,  patches=4, track=True),
    dict(name="D3_track_131k",    suite="D", N_s=2.5e12, L=160.0, h=4.0, dt=0.5,  N_p=131072, patches=4, track=True),
]


def run_campaign(work_root, out_json, omp_threads=4):
    t_start = time.perf_counter()
    causal = cref.check_causal_geometry(TIMES_MM)
    flux_unit = cref.exact_six_face_flux(TIMES_MM, n_s=1e12, n_space=14, n_time=12)
    spec_uv = cref.spectral_volume_reference(160.0, 2.5, 1e12, times_mm=(0.0, 12.0, 24.0, 36.0, 48.0), workers=4)
    probes_unit = cref.direct_all_probes(TIMES_MM, n_s=1e12)
    unit_b_cache = {}
    runs = {}
    for spec in CAMPAIGN_SPECS:
        runs[spec["name"]] = run_single(work_root, spec, unit_b_cache, flux_unit, probes_unit, omp_threads=omp_threads)
    # Two-level Richardson extrapolation (h=5.0 -> h=2.5) for D3 and D4
    richardson = {}
    for tag, coarse_k, fine_k in [("strong_wp14p0", "B1_strong_h5_dt1", "A3_strong_wp14p0"),
                                  ("extreme_wp19p8", "B4_extreme_h5_dt1", "A4_extreme_wp19p8")]:
        dc = runs[coarse_k]["energy_J"]["dH_num"]
        df = runs[fine_k]["energy_J"]["dH_num"]
        dex = runs[fine_k]["energy_J"]["dH_exact"]
        h0 = runs[fine_k]["energy_J"]["H0"]
        dhat = (4.0 * df - dc) / 3.0
        richardson[tag] = dict(
            dH_coarse_J=dc, dH_fine_J=df, dH_richardson_J=dhat, dH_exact_J=dex,
            err_coarse_rel_dH=abs(dc - dex) / abs(dex),
            err_fine_rel_dH=abs(df - dex) / abs(dex),
            err_richardson_rel_dH=abs(dhat - dex) / abs(dex),
            err_richardson_rel_H0=abs(dhat - dex) / h0,
        )
    # Physical interior error of coarse runs vs fine h=2.5 reference
    interior_phys_err = {}
    for coarse_k, ref_k in [("B1_strong_h5_dt1", "A3_strong_wp14p0"),
                            ("B2_strong_h5_dt2", "A3_strong_wp14p0"),
                            ("B3_strong_h4_dt05", "A3_strong_wp14p0"),
                            ("B4_extreme_h5_dt1", "A4_extreme_wp19p8"),
                            ("B5_extreme_h5_dt2", "A4_extreme_wp19p8")]:
        sc_c, sc_r = runs[coarse_k]["series"], runs[ref_k]["series"]
        kc, kr = np.array(sc_c["K_J"]), np.array(sc_r["K_J"])
        uec, uer = np.array(sc_c["UE_J"]), np.array(sc_r["UE_J"])
        ubc, ubr = np.array(sc_c["UB_J"]), np.array(sc_r["UB_J"])
        interior_phys_err[coarse_k] = dict(
            ref=ref_k,
            max_abs_K_err_J=float(np.max(np.abs(kc - kr))),
            max_rel_K_err=float(np.max(np.abs(kc - kr)) / kr[0]),
            max_abs_UE_err_J=float(np.max(np.abs(uec - uer))),
            max_rel_UE_err=float(np.max(np.abs(uec - uer)) / np.max(uer)),
            max_abs_UB_err_J=float(np.max(np.abs(ubc - ubr))),
            max_rel_UB_err=float(np.max(np.abs(ubc - ubr)) / ubr[0]),
        )
    payload = dict(
        metadata=dict(
            smilei_binary=str(pc.SMILEI_BIN),
            smilei_sha256=sha256_file(pc.SMILEI_BIN),
            deck_sha256=sha256_file(DECK),
            omp_threads=omp_threads,
            total_campaign_wall_s=float(time.perf_counter() - t_start),
            beta_x=float(pc.BETA[0]), gamma_mean=float(pc.G_MEAN), k_mean=float(pc.K_MEAN),
            vol_eff_m3=float(pc.VOL_EFF),
            free_pulse_fraction=0.0,
        ),
        causal_window_exact_rational=causal,
        continuum_unit_Ns1e12=dict(
            six_face_dH_J={str(k): v for k, v in flux_unit.items()},
            spectral_Uv_h2p5_J={str(k): v for k, v in spec_uv.items()},
            spectral_dH48_J=float(spec_uv[48.0] - spec_uv[0.0]),
            six_face_vs_spectral_dH48_rel_diff=float(abs((spec_uv[48.0] - spec_uv[0.0]) - flux_unit[48.0]) / abs(flux_unit[48.0])),
        ),
        richardson=richardson,
        interior_physical_error=interior_phys_err,
        runs=runs,
    )
    out_json.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Saved frozen campaign results to {out_json} (total wall={payload['metadata']['total_campaign_wall_s']:.2f}s)")
    return payload


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", type=Path, default=ROOT / "campaign_work")
    ap.add_argument("--out", type=Path, default=ROOT / "results.json")
    ap.add_argument("--threads", type=int, default=4)
    a = ap.parse_args()
    run_campaign(a.work, a.out, omp_threads=a.threads)
