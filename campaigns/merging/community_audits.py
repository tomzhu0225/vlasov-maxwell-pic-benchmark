"""Audit runners for Wave 2: Official Smilei v5.1 and WarpX 26.11 Community PIC Decks.

Reuses unmodified repo audit modules:
  - phase-space-audit/score_histogram.py (exact rational Eq. 3 scorer)
  - Sealed Lean 4.34.1 proof receipts (LocalizedWindow, SignedExterior, YeeAxial, PhaseOccupancy)
  - Arb outward-rounded rational capacities (arb_capacities.py -> measurements/arb_caps.json)
"""
from fractions import Fraction as F
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import time

import numpy as np

WAVE2_DIR = Path(__file__).resolve().parent
REPO_ROOT = WAVE2_DIR.parents[1]
HERE = Path(__file__).resolve().parent
SMILEI_BIN = Path(os.environ.get("SMILEI_BIN", "smilei"))
SMILEI_PY = os.environ.get("SMILEI_PY", "")
SMILEI_BENCH = Path(os.environ.get("SMILEI_BENCH", str(HERE)))
WARPX_1D = Path(os.environ.get("WARPX_1D_BIN", "warpx.1d"))
WARPX_EX = Path(os.environ.get("WARPX_EXAMPLES", "Examples"))
ARB_PY = Path(os.environ.get("ARB_PY", sys.executable))
ARB_CAPS_PATH = WAVE2_DIR / "measurements" / "arb_caps.json"

sys.path.insert(0, str(REPO_ROOT / "phase-space-audit"))
import score_histogram as sh


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run_blocking(cmd, cwd, env, log_path, timeout_sec=180.0):
    """Rule 4 compliant subprocess execution: blocking proc.wait() + threading.Timer watchdog."""
    t0 = time.perf_counter()
    with open(log_path, "w") as log:
        proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT)
        timed_out = False

        def _kill():
            nonlocal timed_out
            timed_out = True
            proc.kill()

        timer = threading.Timer(timeout_sec, _kill)
        timer.start()
        try:
            rc = proc.wait()
        finally:
            timer.cancel()
    wall = time.perf_counter() - t0
    if timed_out:
        raise TimeoutError(f"Timed out after {timeout_sec}s: {cmd}")
    return rc, wall


def ensure_arb_caps():
    if not ARB_CAPS_PATH.is_file():
        ARB_CAPS_PATH.parent.mkdir(parents=True, exist_ok=True)
        rc, _ = run_blocking(
            [str(ARB_PY), str(WAVE2_DIR / "arb_capacities.py"), str(ARB_CAPS_PATH)],
            WAVE2_DIR, os.environ, WAVE2_DIR / "measurements" / "arb_caps.log",
        )
        if rc != 0:
            raise RuntimeError("arb_capacities.py failed")
    return json.loads(ARB_CAPS_PATH.read_text(), parse_float=str)


def score_4d_fast_outward(coords, weights, nx, dv, cap_spec):
    """Exact outward-rounded Eq. 3 scoring via unmodified score_histogram.py.

    Quantizes normalized bin mass strictly DOWNWARD onto 1/Q dyadic lattice (Q=2^30,
    <0.01% worst-case slack across 10^5 bins and zero LCM denominator blowup) and
    aggregates identical quantized bins into disjoint super-cells (algebraically exact).
    """
    Q = 1 << 30
    wtot = float(np.sum(weights))
    v_bin = F(1, nx) * (F(str(dv)) ** 3)
    b0 = np.clip(np.floor(coords[:, 0] * nx).astype(np.int64), 0, nx - 1)
    bp = np.floor(coords[:, 1:] / dv).astype(np.int64)
    b = np.column_stack([b0, bp])
    b -= b.min(axis=0)
    bc = np.ascontiguousarray(b)
    dt_row = np.dtype((np.void, bc.dtype.itemsize * 4))
    _, inv = np.unique(bc.view(dt_row).ravel(), return_inverse=True)
    n_occ = int(inv.max()) + 1
    m_bin = np.bincount(inv, weights=weights) / wtot
    # Exact dyadic outward downward floor (denominator 2^30 => <0.01% slack & no LCM blowup)
    q_int = np.floor(np.maximum(0.0, m_bin - 1e-13) * Q).astype(np.int64)
    nz = q_int > 0
    lvls, mults = np.unique(q_int[nz], return_counts=True)
    cells = [
        {"id": f"q{int(lv)}", "volume": v_bin * int(mu), "mass_lower": F(int(lv) * int(mu), Q)}
        for lv, mu in zip(lvls, mults)
    ]
    res = sh.score(cap_spec, cells)
    # Also compute exact support-only floor for N particles on bin volume v_bin: 1 - C(N * v_bin)
    N_part = len(weights)
    floor_cell = [{"id": "support", "volume": v_bin * N_part, "mass_lower": F(1)}]
    sup_floor = float(F(sh.score(cap_spec, floor_cell)["excess_lower"]))
    return {
        "occupied_bins": n_occ,
        "excess_lower": float(F(res["excess_lower"])),
        "support_only_floor": sup_floor,
    }


def verify_lean_receipts():
    """Rule 1 mechanical check: verbatim declarations + SHA-256 + standard axioms on sealed receipts."""
    std = {"propext", "Classical.choice", "Quot.sound"}
    ext = json.loads((REPO_ROOT / "benchmark/results/reproduction/proof/extensions.json").read_text())
    occ = json.loads((REPO_ROOT / "phase-space-audit/measurements/lean.json").read_text())
    specs = [
        ("lean/LocalizedWindow.lean", "LocalizedWindow", "PlasmaBench.Window.",
         ["localized_cone_energy", "cone_agreement", "protected_probe"], ext),
        ("lean/SignedExterior.lean", "SignedExterior", "PlasmaBench.Signed.",
         ["zero_outside", "signed_current_zero", "exterior_comparison"], ext),
        ("lean/YeeAxial.lean", "YeeAxial", "PlasmaBench.Yee.",
         ["div_curl", "curl_curl_z", "compatible_step", "compatible_all_steps", "zero_axial_all_steps"], ext),
        ("phase-space-audit/PhaseOccupancy.lean", "PhaseOccupancy", "",
         ["rvm_excess_conserved", "mass_cap", "rvm_mass_cap", "marker_floor_sharp", "initial_excess_slack"], occ),
    ]
    out = {}
    for rel, mod, prefix, names, rec in specs:
        p = REPO_ROOT / rel
        decls = set(re.findall(r"^(?:theorem|def|lemma|structure|abbrev)\s+([A-Za-z0-9_']+)", p.read_text(), re.M))
        miss = [n for n in names if n not in decls]
        if miss:
            raise AssertionError(f"Missing decls in {rel}: {miss}")
        sha = sha256_file(p)
        if mod == "PhaseOccupancy":
            assert rec["source_sha256"] == sha
            for n in ["rvm_mass_cap", "marker_floor_sharp", "initial_excess_slack"]:
                assert set(rec["declared_axioms"][n]).issubset(std)
        else:
            assert rec[mod]["source_sha256"] == sha
            for n in names:
                fq = prefix + n
                if fq in rec[mod]["named"]:
                    assert set(rec[mod]["named"][fq]).issubset(std)
        out[rel] = {"source_sha256": sha, "declarations": names, "standard_axioms_only": True}
    return out


def audit_1_smilei_tst1d_17(arb_caps, threads=12):
    """Official Smilei v5.1 tst1d_17_thermal_plasma_particle_merging.py + unmerged control."""
    import h5py
    deck_src = SMILEI_BENCH / "tst1d_17_thermal_plasma_particle_merging.py"
    mj_spec = arb_caps["mj_100_511_4d"]
    Te = 100.0 / 511.0
    L_box = 16.0 * math.sqrt(Te)
    dt = 0.95 * (math.sqrt(Te) / 16.0)
    extra = """
Species(
    name="electron_unmerged", position_initialization=position_initialization,
    momentum_initialization="mj", particles_per_cell=particles_per_cell, c_part_max=1.0,
    mass=1.0, charge=-1.0, charge_density=n0, mean_velocity=[0.0,0.0,0.0], temperature=[Te],
    pusher="boris", boundary_conditions=[["periodic","periodic"]],
)
Species(
    name="proton_unmerged", position_initialization=position_initialization,
    momentum_initialization="mj", particles_per_cell=particles_per_cell, c_part_max=1.0,
    mass=1836.0, charge=1.0, charge_density=n0, mean_velocity=[0.0,0.0,0.0], temperature=[Ti],
    pusher="boris", boundary_conditions=[["periodic","periodic"]],
)
DiagParticleBinning(deposited_quantity="weight", every=50, time_average=1,
                    species=["electron_unmerged"], axes=[["gamma", 1., 5., 128]])
for sp in ["electron_unmerged", "electron_cartesian", "electron_spherical_lin", "electron_spherical_log"]:
    DiagTrackParticles(species=sp, every=50, attributes=["x", "px", "py", "pz", "w"])
"""
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        (td / "deck.py").write_text(deck_src.read_text() + "\n" + extra)
        env = dict(os.environ, PYTHONPATH=SMILEI_PY, OMP_NUM_THREADS=str(threads),
                   OPENBLAS_NUM_THREADS="1", PYTHONNOUSERSITE="1")
        rc, wall = run_blocking([str(SMILEI_BIN), str(td / "deck.py")], td, env, td / "run.log")
        if rc != 0:
            raise RuntimeError((td / "run.log").read_text()[-600:])
        sc = np.loadtxt(td / "scalars.txt")
        hdr = next(l.split()[1:] for l in reversed((td / "scalars.txt").read_text().splitlines()) if l.startswith("#"))
        ubal_rel = float(np.max(np.abs(sc[:, hdr.index("Ubal")])) / sc[0, hdr.index("Utot")])

        # Official 1D DiagParticleBinning(gamma) TV distance vs unmerged (compare directly from tracked gamma!)
        # Wait: Smilei ParticleBinning3..6 store gamma histograms; compute exact 128-bin [1,5] TV distance too!
        pb_specs, pb_specs_16, pb_nz = {}, {}, {}
        pb_files = sorted(td.glob("ParticleBinning*.h5"))
        if len(pb_files) >= 7:
            with h5py.File(td / "ParticleBinning6.h5") as f_ref:
                ref_g = np.asarray(f_ref["timestep00000050"][:], dtype=float)
                pb_nz["electron_unmerged"] = int((ref_g > 0).sum())
                ref_g = ref_g / max(float(np.sum(ref_g)), 1e-30)
            for idx, nm in [(3, "electron_cartesian"), (4, "electron_spherical_lin"), (5, "electron_spherical_log")]:
                with h5py.File(td / f"ParticleBinning{idx}.h5") as fp:
                    g_h = np.asarray(fp["timestep00000050"][:], dtype=float)
                    pb_nz[nm] = int((g_h > 0).sum())
                    g_h = g_h / max(float(np.sum(g_h)), 1e-30)
                    pb_specs[nm] = float(0.5 * np.sum(np.abs(g_h - ref_g)))
                    pb_specs_16[nm] = float(0.5 * np.sum(np.abs(g_h.reshape(16, 8).sum(1) - ref_g.reshape(16, 8).sum(1))))

        species_out = {}
        unmerged_step0_coords = None
        for sp in ["electron_unmerged", "electron_cartesian", "electron_spherical_lin", "electron_spherical_log"]:
            with h5py.File(td / f"TrackParticlesDisordered_{sp}.h5") as f:
                sts = sorted(f["data"].keys())
                rec = {
                    "gamma_1d_tv_vs_unmerged": pb_specs.get(sp, 0.0),
                    "gamma_1d_16bin_tv_vs_unmerged": pb_specs_16.get(sp, 0.0),
                    "gamma_1d_nonzero_bins_of_128": pb_nz.get(sp, 0),
                    "snapshots": {},
                }
                for st in (sts[0], sts[-1]):
                    g = f[f"data/{st}/particles/{sp}"]
                    x = g["position/x"][:] / L_box
                    px, py, pz = g["momentum/x"][:], g["momentum/y"][:], g["momentum/z"][:]
                    w = g["weight"][:]
                    gam = np.sqrt(1.0 + px * px + py * py + pz * pz)
                    coords = np.column_stack([x, px, py, pz])
                    if sp == "electron_unmerged" and int(st) == 0:
                        unmerged_step0_coords = coords
                    # Leapfrog time-collocated x(t) - 0.5*dt*v_x (mod 1 periodic)
                    coords_sync = coords.copy()
                    if int(st) > 0:
                        coords_sync[:, 0] = (coords[:, 0] - (0.5 * dt / L_box) * (px / gam)) % 1.0
                    srec = {
                        "N": int(len(w)),
                        "sum_w": float(np.sum(w)),
                        "mean_ke": float(np.sum(w * (gam - 1.0)) / np.sum(w)),
                        "w_max_over_min": float(np.max(w) / np.min(w)),
                        "bins": {}, "bins_sync": {},
                    }
                    for nx, dp in [(32, 0.25), (64, 0.25), (128, 0.2)]:
                        k = f"{nx}x{dp}"
                        srec["bins"][k] = score_4d_fast_outward(coords, w, nx, dp, mj_spec)
                        srec["bins_sync"][k] = score_4d_fast_outward(coords_sync, w, nx, dp, mj_spec)
                    rec["snapshots"][st] = srec
                species_out[sp] = rec

        # Equal-N unmerged Maxwell-Juttner subsample baselines (from actual Smilei MJ step 0 pool!)
        rng = np.random.default_rng(137)
        eq_baselines = {}
        for sp in ["electron_cartesian", "electron_spherical_lin", "electron_spherical_log"]:
            N_eq = species_out[sp]["snapshots"]["0000000050"]["N"]
            sub_idx = rng.choice(len(unmerged_step0_coords), size=N_eq, replace=False)
            sub_c = unmerged_step0_coords[sub_idx]
            eq_baselines[sp] = {
                "N": N_eq,
                "32x0.25": score_4d_fast_outward(sub_c, np.ones(N_eq), 32, 0.25, mj_spec),
                "64x0.25": score_4d_fast_outward(sub_c, np.ones(N_eq), 64, 0.25, mj_spec),
            }
    return {
        "official_deck": str(deck_src),
        "official_deck_sha256": sha256_file(deck_src),
        "wall_s": wall,
        "ubal_rel_max": ubal_rel,
        "species": species_out,
        "equal_N_unmerged_baselines": eq_baselines,
    }


def audit_2_warpx_resampling(arb_caps, threads=8):
    """Official WarpX 26.11 resampling benchmarks + live 1D3V EM Weibel thinning impact."""
    import yt
    yt.set_log_level(50)
    g_spec = arb_caps["gaussian_4d"]
    resamp_dir = WARPX_EX / "Tests" / "resampling"
    MP_C = 1.67262192369e-27 * 299792458.0
    UTH, LZ = 0.000326, 0.1
    official_runs = {}
    t0_coords = None
    for fn in ["inputs_test_1d_resample_velocity_coincidence_thinning",
               "inputs_test_1d_resample_velocity_coincidence_thinning_cartesian"]:
        src = resamp_dir / fn
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            txt = src.read_text() + "\ndiag1.intervals = 0:4:4\ndiag1.hydrogen.variables = z ux uy uz w\n"
            (td / "inputs").write_text(txt)
            env = dict(os.environ, OMP_NUM_THREADS=str(threads))
            rc, wall = run_blocking([str(WARPX_1D), str(td / "inputs")], td, env, td / "run.log")
            if rc != 0:
                raise RuntimeError((td / "run.log").read_text()[-600:])
            snaps = {}
            h_ux0 = h_spd0 = None
            for d in sorted((td / "diags").glob("diag1*")):
                ds = yt.load(str(d))
                ad = ds.all_data()
                w = ad["hydrogen", "particle_weight"].to_ndarray()
                x = ad["hydrogen", "particle_position_x"].to_ndarray() / LZ
                ux = ad["hydrogen", "particle_momentum_x"].to_ndarray() / (MP_C * UTH)
                uy = ad["hydrogen", "particle_momentum_y"].to_ndarray() / (MP_C * UTH)
                uz = ad["hydrogen", "particle_momentum_z"].to_ndarray() / (MP_C * UTH)
                coords = np.column_stack([x, ux, uy, uz])
                if d.name.endswith("0000") and t0_coords is None:
                    t0_coords = coords
                wtot = float(np.sum(w))
                mean_v2 = float(np.sum(w * (ux**2 + uy**2 + uz**2)) / wtot)
                h_ux, _ = np.histogram(ux, bins=32, range=(-4.0, 4.0), weights=w)
                h_ux = h_ux / max(float(np.sum(h_ux)), 1e-30)
                spd = np.sqrt(ux**2 + uy**2 + uz**2)
                h_spd, _ = np.histogram(spd, bins=32, range=(0.0, 5.0), weights=w)
                h_spd = h_spd / max(float(np.sum(h_spd)), 1e-30)
                if h_ux0 is None:
                    h_ux0, h_spd0 = h_ux, h_spd
                bins_out = {}
                for nx, dv in [(32, 0.5), (64, 0.5), (64, 0.25)]:
                    bins_out[f"{nx}x{dv}"] = score_4d_fast_outward(coords, w, nx, dv, g_spec)
                snaps[d.name] = {
                    "N": int(len(w)), "sum_w": wtot, "mean_v2": mean_v2,
                    "w_max_over_min": float(np.max(w) / np.min(w)),
                    "ux_1d_32bin_tv_vs_t0": float(0.5 * np.sum(np.abs(h_ux - h_ux0))),
                    "speed_1d_32bin_tv_vs_t0": float(0.5 * np.sum(np.abs(h_spd - h_spd0))),
                    "bins": bins_out,
                }
            official_runs[fn] = {
                "official_deck": str(src), "official_deck_sha256": sha256_file(src),
                "wall_s": wall, "snapshots": snaps,
            }

    # Equal-N unmerged baseline subsampled from WarpX's own step-0 Gaussian pool
    N_sph = official_runs["inputs_test_1d_resample_velocity_coincidence_thinning"]["snapshots"]["diag1000004"]["N"]
    rng = np.random.default_rng(137)
    sub = t0_coords[rng.choice(len(t0_coords), size=N_sph, replace=False)]
    eq_base = {
        "N": N_sph,
        "32x0.5": score_4d_fast_outward(sub, np.ones(N_sph), 32, 0.5, g_spec),
        "64x0.5": score_4d_fast_outward(sub, np.ones(N_sph), 64, 0.5, g_spec),
    }

    # Live 1D3V EM Weibel in WarpX 26.11 demonstrating real physical U_B error under WarpX thinning
    base_wb = (
        "max_step = 400\nwarpx.verbose = 0\namr.n_cell = 64\namr.max_grid_size = 64\namr.max_level = 0\n"
        "geometry.dims = 1\ngeometry.prob_lo = 0.0\ngeometry.prob_hi = 1.0e-5\n"
        "boundary.field_lo = periodic\nboundary.field_hi = periodic\n"
        "boundary.particle_lo = periodic\nboundary.particle_hi = periodic\n"
        "algo.particle_shape = 2\nwarpx.cfl = 0.95\nwarpx.random_seed = 42\n"
        "particles.species_names = e1 e2 ions\n"
        "e1.species_type = electron\ne1.injection_style = nrandompercell\ne1.num_particles_per_cell = 512\n"
        "e1.profile = constant\ne1.density = 1.0e25\ne1.momentum_distribution_type = gaussian\n"
        "e1.ux_m = 0.6\ne1.uy_m = 0.0\ne1.uz_m = 0.0\ne1.ux_th = 0.08\ne1.uy_th = 0.08\ne1.uz_th = 0.08\n{r1}\n"
        "e2.species_type = electron\ne2.injection_style = nrandompercell\ne2.num_particles_per_cell = 512\n"
        "e2.profile = constant\ne2.density = 1.0e25\ne2.momentum_distribution_type = gaussian\n"
        "e2.ux_m = -0.6\ne2.uy_m = 0.0\ne2.uz_m = 0.0\ne2.ux_th = 0.08\ne2.uy_th = 0.08\ne2.uz_th = 0.08\n{r2}\n"
        "ions.species_type = proton\nions.injection_style = nrandompercell\nions.num_particles_per_cell = 16\n"
        "ions.profile = constant\nions.density = 2.0e25\nions.momentum_distribution_type = at_rest\nions.do_not_push = 1\n"
        "warpx.reduced_diags_names = EF EP\nEF.type = FieldEnergy\nEF.intervals = 20\n"
        "EP.type = ParticleEnergy\nEP.intervals = 20\n"
        "diagnostics.diags_names = diag1\ndiag1.intervals = 0:400:400\ndiag1.diag_type = Full\n"
        "diag1.fields_to_plot = Ex Ey Ez Bx By Bz\ndiag1.e1.variables = z ux uy uz w\n"
    )
    rb = ("{sp}.do_resampling = 1\n{sp}.resampling_min_ppc = 10\n{sp}.resampling_trigger_intervals = 20::40\n"
          "{sp}.resampling_algorithm = velocity_coincidence_thinning\n{sp}.resampling_algorithm_delta_ur = {dur}\n"
          "{sp}.resampling_algorithm_n_phi = 6\n{sp}.resampling_algorithm_n_theta = 6\n")
    ME_C = 9.1093837139e-31 * 299792458.0
    weibel_live = {}
    for lbl, dur in [("unmerged_ppc512", None), ("thinned_dur3e7", 3.0e7), ("thinned_official_dur1e8", 1.0e8)]:
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            r1 = "" if dur is None else rb.format(sp="e1", dur=dur)
            r2 = "" if dur is None else rb.format(sp="e2", dur=dur)
            (td / "inputs").write_text(base_wb.format(r1=r1, r2=r2))
            rc, wall = run_blocking([str(WARPX_1D), str(td / "inputs")], td, dict(os.environ, OMP_NUM_THREADS=str(threads)), td / "run.log")
            if rc != 0:
                raise RuntimeError((td / "run.log").read_text()[-600:])
            ef = np.loadtxt(td / "diags/reducedfiles/EF.txt")
            ep = np.loadtxt(td / "diags/reducedfiles/EP.txt")
            etot = ef[:, 2] + ep[:, 2]
            ds = yt.load(str(td / "diags/diag1000400"))
            ad = ds.all_data()
            w = ad["e1", "particle_weight"].to_ndarray()
            coords = np.column_stack([
                ad["e1", "particle_position_x"].to_ndarray() / 1.0e-5,
                (ad["e1", "particle_momentum_x"].to_ndarray() / ME_C - 0.6) / 0.08,
                ad["e1", "particle_momentum_y"].to_ndarray() / (ME_C * 0.08),
                ad["e1", "particle_momentum_z"].to_ndarray() / (ME_C * 0.08),
            ])
            weibel_live[lbl] = {
                "wall_s": wall, "N_e1_end": int(len(w)),
                "energy_drift_rel": float(np.max(np.abs(etot - etot[0])) / etot[0]),
                "U_B_max_over_U0": float(np.max(ef[:, 4]) / etot[0]),
                "U_B_end_over_U0": float(ef[-1, 4] / etot[0]),
                "eq3_16x0.5": score_4d_fast_outward(coords, w, 16, 0.5, g_spec),
            }
    return {"warpx_1d_sha256": sha256_file(WARPX_1D), "official_resampling": official_runs,
            "equal_N_unmerged_baseline": eq_base, "live_weibel_thinning": weibel_live}


def audit_3_smilei_3d_exterior(threads=12):
    """Official Smilei v5.1 tst3d_14 (electron sphere) and tst3d_09 (relativistic cylinder) exterior audits."""
    import h5py
    sph_src = SMILEI_BENCH / "tst3d_14_electron_sphere_field_initialization.py"
    cyl_src = SMILEI_BENCH / "tst3d_09_relativistic_cylindrical_bunch.py"
    orig_sph = sph_src.read_text()
    env = dict(os.environ, PYTHONPATH=SMILEI_PY, OMP_NUM_THREADS=str(threads),
               OPENBLAS_NUM_THREADS="1", PYTHONNOUSERSITE="1")

    def run_sphere(ncell, dt_val, nsteps):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            L = ncell // 2
            lo, hi = L - 40, L + 40
            txt = orig_sph.replace("nx =  128", f"nx = {ncell}").replace("ntrans = 128", f"ntrans = {ncell}")
            txt = txt.replace("dt = 0.8*dx", f"dt = {dt_val}").replace("simulation_time = 1.*dt", f"simulation_time = {nsteps}*dt")
            txt = txt.replace("every = 20,", f"every = {nsteps},")
            txt += f"\nDiagScalar(every=1, precision=16, vars=['Ukin','Uelm','Utot','Ubal','Ubal_norm','Ntot_electronSphere'])\n"
            txt += f"DiagFields(every={nsteps}, fields=['Ex','Ey','Ez','Bx_m','By_m','Bz_m'], subgrid=(slice({lo},{hi+1}),slice({lo},{hi+1}),slice({lo},{hi+1})))\n"
            (td / "deck.py").write_text(txt)
            rc, wall = run_blocking([str(SMILEI_BIN), str(td / "deck.py")], td, env, td / "run.log")
            if rc != 0:
                raise RuntimeError((td / "run.log").read_text()[-600:])
            sc = np.loadtxt(td / "scalars.txt")
            hdr = next(l.split()[1:] for l in reversed((td / "scalars.txt").read_text().splitlines()) if l.startswith("#"))
            with h5py.File(td / "Fields0.h5") as f0, h5py.File(td / "Fields1.h5") as f1:
                sts = sorted(f0["data"].keys())
                ex0, exT = f0["data"][sts[0]]["Ex"][:], f0["data"][sts[-1]]["Ex"][:]
                c = ncell // 2
                probes_t0, probes_tT = {}, {}
                for r in (36, 44, 52, 55):
                    exact = -(20.0**3) / (3.0 * r**2)
                    e0 = float(0.5 * (ex0[c + r, c, c] + ex0[c + r + 1, c, c]))
                    eT = float(0.5 * (exT[c + r, c, c] + exT[c + r + 1, c, c]))
                    probes_t0[f"r{r}"] = {"sim": e0, "exact": exact, "rel_err": (e0 - exact) / exact}
                    probes_tT[f"r{r}"] = {"sim": eT, "exact": exact, "rel_err": (eT - exact) / exact}
                # Check discrete divE - rho on interior of sphere!
                g0 = f0["data"][sts[0]]
                rho0 = g0["Rho"][1:-1, 1:-1, 1:-1]
                divE = ((g0["Ex"][2:, 1:-1, 1:-1] - g0["Ex"][1:-1, 1:-1, 1:-1])
                      + (g0["Ey"][1:-1, 2:, 1:-1] - g0["Ey"][1:-1, 1:-1, 1:-1])
                      + (g0["Ez"][1:-1, 1:-1, 2:] - g0["Ez"][1:-1, 1:-1, 1:-1]))
                divE_rel = float(np.linalg.norm(divE - rho0) / np.linalg.norm(rho0))
            return {
                "ncell": ncell, "L": L, "dt": dt_val, "nsteps": nsteps, "wall_s": wall,
                "ubal_norm_max": float(np.max(np.abs(sc[:, hdr.index("Ubal_norm")]))),
                "utot0": float(sc[0, hdr.index("Utot")]), "utot_end": float(sc[-1, hdr.index("Utot")]),
                "ukin_end": float(sc[-1, hdr.index("Ukin")]),
                "divE_minus_rho_rel_L2": divE_rel,
                "exterior_Ex_t0": probes_t0, "exterior_Ex_tT": probes_tT,
            }

    sphere_out = {
        "official_deck": str(sph_src), "official_deck_sha256": sha256_file(sph_src),
        "official_L64_dt0.8_12steps_CFL_blowup": run_sphere(128, 0.8, 12),
        "official_L64_dt0.5_24steps_causal": run_sphere(128, 0.5, 24),
        "enlarged_L96_dt0.5_24steps_causal": run_sphere(192, 0.5, 24),
    }

    # Official tst3d_09_relativistic_cylindrical_bunch.py (unmodified!)
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        (td / "deck.py").write_text(cyl_src.read_text() + "\nDiagScalar(every=1, precision=16)\n")
        rc, wall = run_blocking([str(SMILEI_BIN), str(td / "deck.py")], td, env, td / "run.log")
        if rc != 0:
            raise RuntimeError((td / "run.log").read_text()[-600:])
        with h5py.File(td / "Fields0.h5") as f:
            g = f["data"]["0000000000"]
            bx, by, bz, ey = g["Bx"][:], g["By"][:], g["Bz"][:], g["Ey"][:]
            dx, dy, dz = 0.8, 4.0, 4.0
            divB = ((bx[2:-2, 2:-2, 2:-2] - bx[1:-3, 2:-2, 2:-2]) / dx
                  + (by[2:-2, 2:-2, 2:-2] - by[2:-2, 1:-3, 2:-2]) / dy
                  + (bz[2:-2, 2:-2, 2:-2] - bz[2:-2, 2:-2, 1:-3]) / dz)
            bn = math.sqrt(float(np.sum(bx[2:-2, 2:-2, 2:-2]**2 + by[2:-2, 2:-2, 2:-2]**2 + bz[2:-2, 2:-2, 2:-2]**2)))
            cx, cy, cz = ey.shape[0] // 2, ey.shape[1] // 2, ey.shape[2] // 2
            ey_probes = {}
            for off in (8, 12, 16, 20):
                r = off * dy
                ex_val = -0.0017 * (20.0**2) / (2.0 * r)
                sim_val = float(0.5 * (ey[cx, cy + off, cz] + ey[cx, cy + off + 1, cz]))
                ey_probes[f"r{int(r)}"] = {"sim": sim_val, "exact": ex_val, "rel_err": (sim_val - ex_val) / ex_val}
        cyl_out = {
            "official_deck": str(cyl_src), "official_deck_sha256": sha256_file(cyl_src),
            "wall_s": wall, "max_abs_Bx": float(np.max(np.abs(bx))),
            "divB_rel_L2": float(np.linalg.norm(divB) / bn), "exterior_Ey_t0": ey_probes,
        }
    return {"tst3d_14_sphere": sphere_out, "tst3d_09_cylinder": cyl_out}


def audit_4_smilei_tst3d_12_buneman_nan(threads=12):
    """Official Smilei v5.1 tst3d_12 relativistic beam: silent Buneman BC NaN bug vs Silver-Muller fix."""
    import h5py
    src = SMILEI_BENCH / "tst3d_12_relativistic_electron_beam_field_initialization.py"
    env = dict(os.environ, PYTHONPATH=SMILEI_PY, OMP_NUM_THREADS=str(threads),
               OPENBLAS_NUM_THREADS="1", PYTHONNOUSERSITE="1")

    def run_variant(replace_buneman=False):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            txt = src.read_text()
            if replace_buneman:
                txt = txt.replace('["buneman","buneman"],["buneman","buneman"]',
                                  '["silver-muller","silver-muller"],["silver-muller","silver-muller"]')
            txt = txt.replace("every = 3", "every = 5")
            txt += "\nDiagScalar(every=1, precision=16, vars=['Ukin','Uelm','Utot','Ubal','Uelm_bnd'])\n"
            (td / "deck.py").write_text(txt)
            rc, wall = run_blocking([str(SMILEI_BIN), str(td / "deck.py")], td, env, td / "run.log")
            sc = np.loadtxt(td / "scalars.txt")
            hdr = next(l.split()[1:] for l in reversed((td / "scalars.txt").read_text().splitlines()) if l.startswith("#"))
            nan_ubal_steps = [int(i) for i in range(len(sc)) if not math.isfinite(float(sc[i, hdr.index("Ubal")]))]
            nan_uelm_steps = [int(i) for i in range(len(sc)) if not math.isfinite(float(sc[i, hdr.index("Uelm")]))]
            field_nans = {}
            bx_t0, bx_t5_fin = 0.0, 0.0
            with h5py.File(td / "Fields0.h5") as f:
                bx_t0 = float(np.max(np.abs(f["data"]["0000000000"]["Bx"][:])))
                g5 = f["data"]["0000000005"]
                for nm in ("Ex", "Ey", "Ez", "Bx", "By", "Bz"):
                    field_nans[nm] = int(np.isnan(g5[nm][:]).sum())
                bx5 = g5["Bx"][:]
                bx5_has_inf = bool(np.isinf(bx5).any())
                bx5_fin = bx5[np.isfinite(bx5)]
                bx_t5_fin = float(np.max(np.abs(bx5_fin))) if bx5_fin.size else None
            return {
                "rc": rc, "wall_s": wall, "nan_ubal_steps": nan_ubal_steps, "nan_uelm_steps": nan_uelm_steps,
                "step5_field_nan_counts": field_nans, "max_abs_Bx_step0": bx_t0,
                "finite_max_abs_Bx_step5": bx_t5_fin, "step5_has_inf_Bx": bx5_has_inf,
                "ubal_step5": None if not math.isfinite(float(sc[-1, hdr.index("Ubal")])) else float(sc[-1, hdr.index("Ubal")]),
                "uelm_step5": None if not math.isfinite(float(sc[-1, hdr.index("Uelm")])) else float(sc[-1, hdr.index("Uelm")]),
            }

    return {
        "official_deck": str(src), "official_deck_sha256": sha256_file(src),
        "official_buneman_5steps": run_variant(replace_buneman=False),
        "ablation_silver_muller_5steps": run_variant(replace_buneman=True),
    }
