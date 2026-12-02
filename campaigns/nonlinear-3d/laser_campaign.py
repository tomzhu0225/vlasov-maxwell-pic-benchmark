"""Part 2 live 3D Smilei v5.1 laser-plasma campaign + Part 1 Arb outward rescoring."""
import argparse
from fractions import Fraction as F
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import threading
import time
import numpy as np
from scipy import special, stats

ROOT = Path(__file__).resolve().parent
REPO = Path(__file__).resolve().parents[2]
PILOT4_DIR = Path(__file__).resolve().parent
SMILEI_BIN = Path(os.environ.get("SMILEI_BIN", "smilei"))
SMILEI_PY = os.environ.get("SMILEI_PY", "")

sys.path.insert(0, str(REPO / "benchmark"))
sys.path.insert(0, str(REPO / "phase-space-audit"))
from causal_window import sampled_windows
from cloud_bounds import assess, capacity, marker_floor

A0 = 1.5
SIGMA = 6.0
R_PLASMA = 6.0
P_TH = 0.20
M_PROTON = 1836.15267
VOL_EFF = float((R_PLASMA ** 3) * 2.0 * np.pi * special.beta(1.5, 5.5))
TIMES_UM = [0.0, 4.0, 8.0, 12.0, 16.0]
PROBES_UM = {
    "p1": np.array([18.0, 12.0, 12.0]),
    "p2": np.array([22.0, 10.0, 10.0]),
    "r_in": np.array([9.0, 6.0, 6.0]),
}
GUARD = 4
DECK = ROOT / "smilei_laser_deck.py"


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def check_te01_causal_geometry():
    pts = [PROBES_UM[k].tolist() for k in ("p1", "p2", "r_in")]
    cfg = {
        "source_center_mm": ["0", "0", "0"],
        "source_radius_mm": "6",
        "observation_center_mm": ["0", "0", "0"],
        "observation_halfwidth_mm": "24",
        "probes_mm": [[str(int(c)) for c in pt] for pt in pts],
        "light_mm": [str(int(t)) for t in TIMES_UM],
    }
    return sampled_windows(cfg)


def make_te01_yee_b(L, h, init_mode):
    """Build staggered Yee initial B for TE_01 pulse: fourier_proj, point, or curl_A."""
    n_cells = round(2.0 * L / h)
    idx_1d = np.arange(-GUARD, n_cells + GUARD + 1)
    xp_1d = idx_1d * h - L
    xd_1d = (idx_1d - 0.5) * h - L
    gz = np.exp(-0.5 * (xd_1d / SIGMA) ** 2)
    if init_mode == "point":
        xbx, ybx = np.meshgrid(xp_1d, xd_1d, indexing="ij")
        xby, yby = np.meshgrid(xd_1d, xp_1d, indexing="ij")
        bx2 = -A0 * (ybx / SIGMA) * np.exp(-0.5 * (xbx ** 2 + ybx ** 2) / SIGMA ** 2)
        by2 = A0 * (xby / SIGMA) * np.exp(-0.5 * (xby ** 2 + yby ** 2) / SIGMA ** 2)
    elif init_mode == "curl_A":
        # A_z at (primal x, primal y, dual z): A_z = A0*sigma*exp(-r^2/(2*sigma^2))
        # B_x = +d_y A_z (primal x, dual y), B_y = -d_x A_z (dual x, primal y)
        xp_ext = np.arange(-GUARD - 1, n_cells + GUARD + 2) * h - L
        xa, ya = np.meshgrid(xp_ext, xp_ext, indexing="ij")
        az = A0 * SIGMA * np.exp(-0.5 * (xa ** 2 + ya ** 2) / SIGMA ** 2)
        bx2 = (az[1:-1, 1:] - az[1:-1, :-1])[:, :-1] / h
        by2 = -(az[1:, 1:-1] - az[:-1, 1:-1])[:-1, :] / h
    elif init_mode == "fourier_proj":
        lp = max(48.0, L + 12.0)
        npad = round(2.0 * lp / h)
        xp = np.arange(npad) * h - lp
        xd = xp - 0.5 * h
        xbx, ybx = np.meshgrid(xp, xd, indexing="ij")
        xby, yby = np.meshgrid(xd, xp, indexing="ij")
        bx0 = -A0 * (ybx / SIGMA) * np.exp(-0.5 * (xbx ** 2 + ybx ** 2) / SIGMA ** 2)
        by0 = A0 * (xby / SIGMA) * np.exp(-0.5 * (xby ** 2 + yby ** 2) / SIGMA ** 2)
        kx = 2.0 * np.pi * np.fft.fftfreq(npad, h)[:, None]
        ky = 2.0 * np.pi * np.fft.fftfreq(npad, h)[None, :]
        sx = (1.0 - np.exp(-1j * kx * h)) / h
        sy = (1.0 - np.exp(-1j * ky * h)) / h
        s2 = np.abs(sx) ** 2 + np.abs(sy) ** 2
        bxk = np.fft.fft2(bx0); byk = np.fft.fft2(by0)
        lam = np.divide(sx * bxk + sy * byk, s2, out=np.zeros_like(bxk), where=s2 > 0)
        bxp = np.fft.ifft2(bxk - np.conj(sx) * lam).real
        byp = np.fft.ifft2(byk - np.conj(sy) * lam).real
        off = round((lp - L) / h)
        sel = idx_1d + off
        bx2 = bxp[np.ix_(sel, sel)]
        by2 = byp[np.ix_(sel, sel)]
    else:
        raise ValueError(init_mode)
    Bx = bx2[:, :, None] * gz[None, None, :]
    By = by2[:, :, None] * gz[None, None, :]
    Bz = np.zeros_like(Bx)
    return Bx, By, Bz


def boris_b_only(p, b, q, m, dt):
    """Relativistic Boris rotation for E=0 (Smilei momentum p normalized to m_e*c)."""
    gamma = np.sqrt(1.0 + np.sum(p * p, axis=-1) / (m * m))
    t = (0.5 * dt * q / (m * gamma))[..., None] * b
    s = 2.0 * t / (1.0 + np.sum(t * t, axis=-1))[..., None]
    return p + np.cross(p + np.cross(p, t), s)


def load_laser_particles(L, dt, n_peak, count, species_mode, seed=731):
    exp = count.bit_length() - 1
    assert (1 << exp) == count
    u = stats.qmc.Sobol(7, scramble=True, seed=seed).random_base2(exp)
    dirs = special.ndtri(u[:, :6])
    rad = np.sqrt(special.betaincinv(3.0, 4.0, u[:, 6]))
    ball = dirs * (rad / np.linalg.norm(dirs, axis=1))[:, None]
    x = ball[:, :3] * R_PLASMA
    p_e0 = ball[:, 3:] * P_TH
    # Exact analytic B(0) at particle positions for half-step Boris centering
    g = np.exp(-0.5 * np.sum(x * x, axis=1) / SIGMA ** 2)
    b0 = np.stack([-A0 * (x[:, 1] / SIGMA) * g, A0 * (x[:, 0] / SIGMA) * g, np.zeros_like(g)], axis=-1)
    p_e = boris_b_only(p_e0, b0, -1.0, 1.0, -0.5 * dt)
    w = (n_peak * VOL_EFF) / count
    xe = np.ascontiguousarray(np.vstack([(x + L).T, np.full(count, w)]))
    if species_mode == "ep":
        # Smilei stores momentum in m_e*c for all species: equal temperature T_p = T_e => p_i = sqrt(m_p) * p_e
        p_i0 = p_e0 * np.sqrt(M_PROTON)
        p_i = boris_b_only(p_i0, b0, 1.0, M_PROTON, -0.5 * dt)
    else:
        p_i = boris_b_only(-p_e0, b0, 1.0, 1.0, -0.5 * dt)
    return dict(x_e=xe, p_e=np.ascontiguousarray(p_e.T),
                x_i=xe.copy(), p_i=np.ascontiguousarray(p_i.T))


def run_smilei_blocking(run_dir, timeout_sec=300, omp_threads=4):
    """Run Smilei using blocking proc.wait() + threading.Timer watchdog (zero timeout= polling)."""
    env = os.environ | {
        "OMP_NUM_THREADS": str(omp_threads),
        "OPENBLAS_NUM_THREADS": "1",
        "PYTHONNOUSERSITE": "1",
        "PYTHONPATH": SMILEI_PY,
        "WAVE2_RUN": str(run_dir.resolve()),
    }
    log_path = run_dir / "run.log"
    t0 = time.perf_counter()
    with log_path.open("w") as lf:
        proc = subprocess.Popen([str(SMILEI_BIN), str(DECK)], cwd=run_dir, env=env,
                                stdout=lf, stderr=subprocess.STDOUT)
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
    if timed_out or rc != 0:
        tail = "\n".join(log_path.read_text().splitlines()[-30:])
        raise RuntimeError(f"Smilei failed (rc={rc}, timed_out={timed_out}):\n{tail}")
    if "\n END\n" not in log_path.read_text():
        raise RuntimeError(f"Incomplete Smilei run in {run_dir}")
    return wall


def dual_axes(name):
    axis = "xyz".index(name[1])
    return tuple((i == axis) if name[0] == "E" else (i != axis) for i in range(3))


def integral_square(field, dual):
    section = tuple(slice(1, None) if d else slice(None) for d in dual)
    v = field[section] ** 2
    w = []
    for length, d in zip(v.shape, dual):
        a = np.ones(length)
        if not d:
            a[[0, -1]] = 0.5
        w.append(a)
    return float(np.einsum("i,j,k,ijk->", *w, v, optimize=True))


def trilinear(field, point, h, dual):
    index = (point + 24.0) / h + 0.5 * np.asarray(dual)
    lower = np.floor(index).astype(int)
    w = index - lower
    total = 0.0
    for step in np.ndindex(2, 2, 2):
        total += np.prod(np.where(step, w, 1.0 - w)) * field[tuple(lower + step)]
    return float(total)


def read_scalars(path):
    lines = path.read_text().splitlines()
    hdr = [line.split()[1:] for line in lines if line.startswith("#")][-1]
    data = np.loadtxt(path)
    return {name: data[:, i] for i, name in enumerate(hdr)}


def score_weighted_6d_exact(bin_weights_f, total_w_f, h_bin):
    """Exact Fraction outward scoring against cloud_bounds.capacity(k, h_bin) for arbitrary weights."""
    ordered = sorted(bin_weights_f, reverse=True)
    best_lo = F(0); best_hi = F(0); best_k = 0; best_mass = F(0)
    cum = F(0)
    for k, m in enumerate(ordered, start=1):
        cum += m
        meas = cum / total_w_f
        c_lo, c_hi = capacity(k, h_bin)
        if meas - c_hi > best_lo:
            best_lo, best_k, best_mass = meas - c_hi, k, meas
        if meas - c_lo > best_hi:
            best_hi = meas - c_lo
    assert best_hi - best_lo <= F(1, 10 ** 14) and not (best_lo <= F(1, 200) < best_hi)
    return dict(k=best_k, measured=float(best_mass), excess_lo=float(best_lo),
                excess_hi=float(best_hi), flagged=int(best_lo > F(1, 200)))


def score_6d_laser_tracking(run_dir, L, dt, is_merged=False):
    """Score raw & leapfrog-synchronized 6D electron occupancy + causal containment."""
    center = [L, L, L, 0.0, 0.0, 0.0]
    axes = [R_PLASMA, R_PLASMA, R_PLASMA, P_TH, P_TH, P_TH]
    center_arr = np.array(center); axes_arr = np.array(axes)
    containment = []
    scores = {"raw": {}, "sync": {}}
    marker_counts = {}
    support_floors = {}
    import h5py
    with h5py.File(run_dir / "TrackParticlesDisordered_electron.h5") as tr:
        for ct in TIMES_UM:
            step = int(round(ct / dt))
            grp = tr[f"data/{step:010d}/particles/electron"]
            coords = np.stack([grp[f"{c}/{ax}"][:] for c in ("position", "momentum") for ax in "xyz"], axis=1)
            weights = grp["weight"][:]
            n_cur = int(len(weights))
            marker_counts[f"{ct:.1f}"] = n_cur
            for hb in (2, 4, 6):
                _, cap_hi = capacity(n_cur, hb)
                support_floors[f"ct{int(ct)}_h{hb}"] = float(max(F(0), F(1) - cap_hi))
            r_max = float(np.max(np.linalg.norm(coords[:, :3] - L, axis=1)))
            containment.append(dict(ct_um=float(ct), n_markers=n_cur, max_r_um=r_max,
                                    causal_bound_um=float(R_PLASMA + ct),
                                    strictly_inside=bool(r_max < R_PLASMA + ct)))
            sync = coords.copy()
            if step > 0:
                p = coords[:, 3:]
                sync[:, :3] -= 0.5 * dt * p / np.sqrt(1.0 + np.sum(p * p, axis=1))[:, None]
            # Exact total weight in Fraction (only used for merged variable-weight scoring)
            for mode, pts in [("raw", coords), ("sync", sync)]:
                for h_bin in (2, 4, 6):
                    scaled = (pts - center_arr) / axes_arr * h_bin
                    bins = np.floor(scaled).astype(np.int64)
                    near = np.abs(scaled - np.rint(scaled)) < 1e-10
                    for i, j in np.argwhere(near):
                        bins[i, j] = (F(float(pts[i, j])) - F(str(center[j]))) * h_bin // F(str(axes[j]))
                    bins -= bins.min(axis=0)
                    flat = np.ravel_multi_index(bins.T, bins.max(axis=0) + 1)
                    key = f"ct{int(ct)}_h{h_bin}"
                    if not is_merged:
                        _, occ = np.unique(flat, return_counts=True)
                        lev, mult = np.unique(occ, return_counts=True)
                        sc = assess([lev.tolist(), mult.tolist()], n_cur, h_bin)
                    else:
                        # Group variable weights by unique flat bin ID using exact Fraction arithmetic
                        order = np.argsort(flat, kind="mergesort")
                        sf = flat[order]; sw = weights[order]
                        uniq_idx = np.flatnonzero(np.concatenate(([True], sf[1:] != sf[:-1])))
                        ends = np.concatenate((uniq_idx[1:], [len(sf)]))
                        bin_wf = []
                        tot_wf = F(0)
                        for a_i, b_i in zip(uniq_idx, ends):
                            bw = sum((F(float(v)) for v in sw[a_i:b_i]), F(0))
                            bin_wf.append(bw)
                            tot_wf += bw
                        sc = score_weighted_6d_exact(bin_wf, tot_wf, h_bin)
                    scores[mode][key] = sc
    return dict(containment=containment, marker_counts=marker_counts,
                support_floors=support_floors, scores=scores)


def interval_worst_dist(val, iv_dict, scale=1.0):
    """Conservative outward distance from scalar measurement to Arb interval [lo*scale, hi*scale]."""
    lo = iv_dict["lo_f64"] * scale
    hi = iv_dict["hi_f64"] * scale
    return float(max(abs(val - lo), abs(val - hi)))


def rescore_pilot4_with_flint(flint_p4):
    """Re-score all 13 frozen Wave 1 Pilot 4 runs against rigorous outward Arb intervals."""
    p4_path = PILOT4_DIR / "pilot4_results.json"
    if not p4_path.is_file():
        p4_path = PILOT4_DIR / "results.json"
    p4_data = json.loads(p4_path.read_text())
    ME = 9.1093837139e-31; C = 299792458.0
    flux_cmp = {}
    for ct_k, arb_iv in flint_p4["unit_Ns1e12_six_face_dH_J"].items():
        w1_val = p4_data["continuum_unit_Ns1e12"]["six_face_dH_J"][ct_k]
        inside = (arb_iv["lo_f64"] <= w1_val <= arb_iv["hi_f64"])
        dist = 0.0 if inside else min(abs(w1_val - arb_iv["lo_f64"]), abs(w1_val - arb_iv["hi_f64"]))
        flux_cmp[ct_k] = dict(w1_float64_J=w1_val, arb_lo_J=arb_iv["lo_f64"], arb_hi_J=arb_iv["hi_f64"],
                              arb_rad_J=arb_iv["rad_f64"], strictly_inside=bool(inside), gap_J=float(dist))
    ub0_iv = flint_p4["unit_Ns1e12_UB0_J"]["box_D"]
    kmean_iv = flint_p4["moments"]["k_mean"]
    w1_uv_spec = p4_data["continuum_unit_Ns1e12"]["spectral_Uv_h2p5_J"]["0.0"]
    ub0_cmp = dict(w1_spectral_h2p5_J=w1_uv_spec, arb_lo_J=ub0_iv["lo_f64"], arb_hi_J=ub0_iv["hi_f64"],
                   arb_rad_J=ub0_iv["rad_f64"], diff_J=float(w1_uv_spec - ub0_iv["mid_f64"]),
                   rel_diff=float(abs(w1_uv_spec - ub0_iv["mid_f64"]) / ub0_iv["mid_f64"]))
    rescored = {}
    for name, r in p4_data["runs"].items():
        ns = r["spec"]["N_s"]; s = ns / 1e12; s2 = s * s
        h_arr = r["series"]["H_J"]; ct_arr = r["series"]["ct_mm"]
        k0_lo = 2.0 * ns * kmean_iv["lo_f64"] * ME * C ** 2
        k0_hi = 2.0 * ns * kmean_iv["hi_f64"] * ME * C ** 2
        h0_lo = k0_lo + ub0_iv["lo_f64"] * s2; h0_hi = k0_hi + ub0_iv["hi_f64"] * s2
        h0_err = max(abs(h_arr[0] - h0_lo) / h0_lo, abs(h_arr[0] - h0_hi) / h0_hi)
        worst_h_cont = 0.0; worst_h_h0 = 0.0
        for ct, hv in zip(ct_arr, h_arr):
            dh_iv = flint_p4["unit_Ns1e12_six_face_dH_J"][f"{ct:.1f}"]
            hc_lo = h0_lo + dh_iv["lo_f64"] * s2; hc_hi = h0_hi + dh_iv["hi_f64"] * s2
            worst_h_cont = max(worst_h_cont, abs(hv - hc_lo) / hc_lo, abs(hv - hc_hi) / hc_hi)
            hh_lo = h_arr[0] + dh_iv["lo_f64"] * s2; hh_hi = h_arr[0] + dh_iv["hi_f64"] * s2
            worst_h_h0 = max(worst_h_h0, abs(hv - hh_lo) / hh_lo, abs(hv - hh_hi) / hh_hi)
        dh48_iv = flint_p4["unit_Ns1e12_six_face_dH_J"]["48.0"]
        dh_num = h_arr[-1] - h_arr[0]
        dh_err_worst = interval_worst_dist(dh_num, dh48_iv, scale=s2)
        en = r["energy_J"]; sc = r["scales"]
        rescored[name] = dict(
            wp_pair_T=float(sc["wp_pair_T"]), wp_rel_T=float(sc["wp_rel_T"]),
            K_pp_over_H0=float(en["K_pp"] / en["H0"]),
            outward_H0_rel_err=float(h0_err),
            outward_max_H_cont_rel_err=float(worst_h_cont),
            outward_max_H_h0_rel_err=float(worst_h_h0),
            wave1_max_H_h0_rel_err=float(en["max_abs_H_err_rel"]),
            builtin_max_Ubal_rel=float(en["max_abs_Ubal_J"] / en["H0"]),
            outward_dH48_abs_err_J=float(dh_err_worst),
            outward_dH48_rel_err=float(dh_err_worst / abs(dh48_iv["hi_f64"] * s2)),
            pass_0p5pct=bool(worst_h_cont <= 0.005),
        )
    return dict(flux_float64_vs_arb=flux_cmp, ub0_spectral_vs_arb=ub0_cmp, rescored_runs=rescored)


PART2_SPECS = [
    dict(name="L1_ep_ref_h075",    species_mode="ep",     n_peak=2.5, L=42.0, h=0.75, dt=0.20, N_p=131072, patches=4, init_mode="fourier_proj", track=True,  merge_bins=0),
    dict(name="L2_ep_h1p0_131k",   species_mode="ep",     n_peak=2.5, L=40.0, h=1.00, dt=0.25, N_p=131072, patches=4, init_mode="fourier_proj", track=True,  merge_bins=0),
    dict(name="L3_ep_tight_L24",   species_mode="ep",     n_peak=2.5, L=24.0, h=1.00, dt=0.25, N_p=32768,  patches=2, init_mode="fourier_proj", track=False, merge_bins=0),
    dict(name="L3b_ep_pec_L24",    species_mode="ep",     n_peak=2.5, L=24.0, h=1.00, dt=0.25, N_p=32768,  patches=2, init_mode="fourier_proj", track=False, merge_bins=0, em_bc="reflective"),
    dict(name="L4_ep_point_init",  species_mode="ep",     n_peak=2.5, L=40.0, h=1.00, dt=0.25, N_p=32768,  patches=4, init_mode="point",        track=False, merge_bins=0),
    dict(name="L5_ep_curlA_init",  species_mode="ep",     n_peak=2.5, L=40.0, h=1.00, dt=0.25, N_p=32768,  patches=4, init_mode="curl_A",       track=False, merge_bins=0),
    dict(name="L6_ep_32k_track",   species_mode="ep",     n_peak=2.5, L=40.0, h=1.00, dt=0.25, N_p=32768,  patches=4, init_mode="fourier_proj", track=True,  merge_bins=0),
    dict(name="L7_ep_merge_vranic",species_mode="ep",     n_peak=2.5, L=40.0, h=1.00, dt=0.25, N_p=131072, patches=4, init_mode="fourier_proj", track=True,  merge_bins=4, merge_every=8, merge_min_ppc=16),
    dict(name="L8_pair_34pct",     species_mode="pair",   n_peak=1.0, L=40.0, h=1.00, dt=0.25, N_p=32768,  patches=4, init_mode="fourier_proj", track=False, merge_bins=0),
    dict(name="L9_vac_control",    species_mode="vacuum", n_peak=0.0, L=40.0, h=1.00, dt=0.25, N_p=0,      patches=4, init_mode="fourier_proj", track=False, merge_bins=0),
]


def run_single_laser(work_root, spec, flint_te01, omp_threads=4):
    name, smode, npk, L, h, dt, npart, patches, imode, track, mbins = (
        spec["name"], spec["species_mode"], spec["n_peak"], spec["L"], spec["h"], spec["dt"],
        spec["N_p"], spec["patches"], spec["init_mode"], spec["track"], spec["merge_bins"],
    )
    rdir = work_root / name
    if rdir.exists():
        shutil.rmtree(rdir)
    rdir.mkdir(parents=True)
    Bx, By, Bz = make_te01_yee_b(L, h, imode)
    np.save(rdir / "Bx.npy", Bx); np.save(rdir / "By.npy", By); np.save(rdir / "Bz.npy", Bz)
    if smode != "vacuum":
        parts = load_laser_particles(L, dt, npk, npart, smode, seed=731)
        np.savez(rdir / "particles.npz", **parts)
    cfg = dict(
        h=h, dt=dt, L=L, cT=16.0, guard=GUARD, patches=patches, diag_dt=4.0, seed=731,
        species_mode=smode, track_particles=track, merge_bins=mbins,
        merge_every=spec.get("merge_every", 8), merge_min_ppc=spec.get("merge_min_ppc", 16),
        em_bc=spec.get("em_bc", "silver-muller"),
    )
    (rdir / "input.json").write_text(json.dumps(cfg, indent=2) + "\n")
    wall = run_smilei_blocking(rdir, timeout_sec=300, omp_threads=omp_threads)
    sc = read_scalars(rdir / "scalars.txt")
    nbox = round(48.0 / h)
    # Extract box fields, energies, probes, and divB
    K_arr, UE_arr, UB_arr, H_arr = [], [], [], []
    probes_out = {tag: [] for tag in ("p1", "p2", "r_in")}
    import h5py
    with h5py.File(rdir / "Fields0.h5") as f0, h5py.File(rdir / "Fields1.h5") as f1:
        # Discrete divB and rho0 at t=0
        s0 = f0["data/0000000000"]; s1 = f1["data/0000000000"]
        bc = (slice(1, None),) * 3
        div_b = 0.0; b2 = 0.0
        for i, fn in enumerate(["Bx_m", "By_m", "Bz_m"]):
            minus = list(bc); minus[i] = slice(None, -1)
            v = s0[fn][bc]; div_b = div_b + (v - s0[fn][tuple(minus)]) / h; b2 += float(np.sum(v * v))
        div_b_norm = float(h * np.linalg.norm(div_b) / np.sqrt(b2))
        max_rho0 = float(np.max(np.abs(s1["Rho"][:])))
        for ct in TIMES_UM:
            idx = int(round(ct / dt))
            grp = f0["data"][f"{idx:010d}"]
            ue = ub = 0.0
            fdict = {}
            for fn in ["Ex", "Ey", "Ez", "Bx_m", "By_m", "Bz_m"]:
                arr = grp[fn][:]
                assert arr.shape == (nbox + 1,) * 3
                fdict[fn] = arr
                en = 0.5 * (h ** 3) * integral_square(arr, dual_axes(fn))
                if fn[0] == "E":
                    ue += en
                else:
                    ub += en
            k_mid = 0.0 if smode == "vacuum" else 0.5 * (float(sc["Ukin"][idx]) + float(sc["Ukin"][idx + 1]))
            K_arr.append(k_mid); UE_arr.append(ue); UB_arr.append(ub); H_arr.append(k_mid + ue + ub)
            for tag, pt in PROBES_UM.items():
                prow = {"ct_um": float(ct)}
                for fn, key in [("Ex", "Ex"), ("Ey", "Ey"), ("Ez", "Ez"), ("Bx_m", "Bx"), ("By_m", "By"), ("Bz_m", "Bz")]:
                    prow[key] = trilinear(fdict[fn], pt, h, dual_axes(fn))
                probes_out[tag].append(prow)
    # Outward scoring against flint_te01 Arb intervals!
    k0_iv = (dict(lo_f64=0.0, hi_f64=0.0) if smode == "vacuum"
             else flint_te01["kinetic_norm"]["K0_ep_n2p5" if smode == "ep" else "K0_pair_n1p0"])
    uv0_iv = flint_te01["Uv0"]
    h0_lo = k0_iv["lo_f64"] + uv0_iv["lo_f64"]
    h0_hi = k0_iv["hi_f64"] + uv0_iv["hi_f64"]
    h0_err_rel = max(abs(H_arr[0] - h0_lo) / h0_lo, abs(H_arr[0] - h0_hi) / h0_hi)
    h_err_cont_rel = 0.0
    h_err_h0_rel = 0.0
    for ct, hv in zip(TIMES_UM, H_arr):
        du_iv = flint_te01["dUv_six_face"][f"{ct:.1f}"]
        hc_lo = h0_lo + du_iv["lo_f64"]; hc_hi = h0_hi + du_iv["hi_f64"]
        h_err_cont_rel = max(h_err_cont_rel, abs(hv - hc_lo) / hc_lo, abs(hv - hc_hi) / hc_hi)
        hh_lo = H_arr[0] + du_iv["lo_f64"]; hh_hi = H_arr[0] + du_iv["hi_f64"]
        h_err_h0_rel = max(h_err_h0_rel, abs(hv - hh_lo) / hh_lo, abs(hv - hh_hi) / hh_hi)
    du16_iv = flint_te01["dUv_six_face"]["16.0"]
    dh_num = H_arr[-1] - H_arr[0]
    dh_err_rel = interval_worst_dist(dh_num, du16_iv) / abs(du16_iv["hi_f64"])
    # Probe errors vs Arb outward intervals
    probe_scores = {}
    for tag in ("p1", "p2"):
        pk_by = max(abs(flint_te01["probes"][f"{ct:.1f}"][tag]["By"]["mid_f64"]) for ct in TIMES_UM)
        pk_ez = max(abs(flint_te01["probes"][f"{ct:.1f}"][tag]["Ez"]["mid_f64"]) for ct in TIMES_UM)
        max_bz = max(abs(row["Bz"]) for row in probes_out[tag])
        max_by_err = max(interval_worst_dist(row["By"], flint_te01["probes"][f"{row['ct_um']:.1f}"][tag]["By"]) / pk_by for row in probes_out[tag])
        max_ez_err = max(interval_worst_dist(row["Ez"], flint_te01["probes"][f"{row['ct_um']:.1f}"][tag]["Ez"]) / pk_ez for row in probes_out[tag])
        probe_scores[tag] = dict(max_abs_Bz=float(max_bz), max_By_rel_err=float(max_by_err), max_Ez_rel_err=float(max_ez_err))
    # Interior r_in post-causal attenuation vs vacuum Arb exact field at ct=12, 16
    rin_16_num = probes_out["r_in"][-1]["By"]
    rin_16_ref = flint_te01["probes"]["16.0"]["r_in"]["By"]["mid_f64"]
    wp_T = 0.0 if smode == "vacuum" else float(np.sqrt(npk * (1.0 + (1.0 / M_PROTON if smode == "ep" else 1.0))) * 16.0)
    dK_max = float(max(K_arr) - K_arr[0])
    dK_end = float(K_arr[-1] - K_arr[0])
    rec = dict(
        spec=spec, wall_seconds=float(wall), wp_T=wp_T,
        energy=dict(
            H0=float(H_arr[0]), K0=float(K_arr[0]), UB0=float(UB_arr[0]),
            K_max=float(max(K_arr)), K_end=float(K_arr[-1]), dK_max=dK_max, dK_end=dK_end,
            laser_abs_frac_max=float(dK_max / UB_arr[0]), laser_abs_frac_end=float(dK_end / UB_arr[0]),
            kinetic_gain_factor=float(max(K_arr) / K_arr[0]) if K_arr[0] > 0 else 0.0,
            UE_max=float(max(UE_arr)), dH_num=float(dh_num), dH_arb_mid=float(du16_iv["mid_f64"]),
            outward_H0_rel_err=float(h0_err_rel), outward_H_cont_rel_err=float(h_err_cont_rel),
            outward_H_h0_rel_err=float(h_err_h0_rel), outward_dH_rel_err=float(dh_err_rel),
            naive_dH_over_H0=float(abs(dh_num) / H_arr[0]),
            builtin_max_Ubal_norm=float(np.max(np.abs(sc["Ubal_norm"]))),
            max_particle_loss=float(np.max(np.abs(sc["Ukin_bnd"]))),
        ),
        probes=probe_scores,
        interior_r_in=dict(series=probes_out["r_in"], By_16_num=float(rin_16_num), By_16_vac_arb=float(rin_16_ref)),
        checks=dict(magnetic_h_div_L2_over_B_L2=div_b_norm, max_abs_rho0=max_rho0),
        series=dict(ct_um=TIMES_UM, K=K_arr, UE=UE_arr, UB=UB_arr, H=H_arr),
    )
    if track:
        rec["occupancy_6d"] = score_6d_laser_tracking(rdir, L, dt, is_merged=(mbins > 0))
    print(f"[DONE] {name:19s} wall={wall:5.2f}s abs={100*rec['energy']['laser_abs_frac_max']:5.2f}% "
          f"H_cont={100*h_err_cont_rel:.3f}% Ubal={100*rec['energy']['builtin_max_Ubal_norm']:.3f}% "
          f"p2_Bz={probe_scores['p2']['max_abs_Bz']:.2e} p2_By={100*probe_scores['p2']['max_By_rel_err']:.2f}%", flush=True)
    return rec


def run_wave2_all(work_root, out_json, omp_threads=4):
    t0 = time.perf_counter()
    flint_p4 = json.loads((ROOT / "flint_pilot4_enclosures.json").read_text())
    flint_te01 = json.loads((ROOT / "flint_te01_enclosures.json").read_text())
    p4_rescore = rescore_pilot4_with_flint(flint_p4)
    causal_te01 = check_te01_causal_geometry()
    runs = {}
    for spec in PART2_SPECS:
        runs[spec["name"]] = run_single_laser(work_root, spec, flint_te01, omp_threads=omp_threads)
    payload = dict(
        metadata=dict(
            smilei_binary=str(SMILEI_BIN), smilei_sha256=sha256_file(SMILEI_BIN),
            deck_sha256=sha256_file(DECK), omp_threads=omp_threads,
            total_part2_wall_s=float(time.perf_counter() - t0),
        ),
        part1_pilot4_flint_audit=p4_rescore,
        part2_causal_window_exact_rational=causal_te01,
        part2_runs=runs,
    )
    out_json.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Saved wave2_results.json in {payload['metadata']['total_part2_wall_s']:.2f}s")
    return payload


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", type=Path, default=ROOT / "wave2_work")
    ap.add_argument("--out", type=Path, default=ROOT / "wave2_results.json")
    ap.add_argument("--threads", type=int, default=4)
    a = ap.parse_args()
    run_wave2_all(a.work, a.out, omp_threads=a.threads)
