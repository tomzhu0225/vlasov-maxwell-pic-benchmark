"""Continuum reference evaluators (6-face flux, spectral Maxwell, causal window, 6D occupancy)."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
import time
import numpy as np
from scipy import fft, special

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "benchmark"))
sys.path.insert(0, str(REPO / "benchmark" / "smilei"))
sys.path.insert(0, str(REPO / "phase-space-audit"))

from causal_window import sampled_windows
from homogeneous import CurlEvolution, simpson_weights, smoother
from cloud_bounds import assess, marker_floor
import pilot4_physics_core as pc

PROBE_NEAR_WALL = np.array([[70.0, 50.0, 20.0], [-70.0, -50.0, -20.0]])
PROBE_INTERIOR = np.array([32.0, 20.0, 10.0])


def check_causal_geometry(times_mm):
    """Run repo's exact-rational causal_window.py on D, p_pm, q_pm, and r_in."""
    all_probes = pc.PROBES.tolist() + PROBE_NEAR_WALL.tolist() + [PROBE_INTERIOR.tolist()]
    cfg = {
        "source_center_mm": ["0", "0", "0"],
        "source_radius_mm": "20",
        "observation_center_mm": ["0", "0", "0"],
        "observation_halfwidth_mm": "80",
        "probes_mm": [[str(int(c)) for c in pt] for pt in all_probes],
        "light_mm": [str(int(t)) for t in times_mm],
    }
    return sampled_windows(cfg)


def exact_six_face_flux(times_mm, n_s=1e12, n_space=14, n_time=12):
    """Exact 6-face Poynting flux integral from direct 3D boosted-charge quadrature."""
    rq, wq = special.roots_legendre(12)
    rq = 0.5 * (rq + 1.0); wq = 0.5 * wq
    rw = wq * (1.0 - rq**2)**pc.NU * rq**2; rw /= rw.sum()
    mq, wmq = special.roots_legendre(10)
    nphi = 12
    phi = np.linspace(0.0, 2.0 * np.pi, nphi, endpoint=False)
    R3, M3, P3 = np.meshgrid(rq, mq, phi, indexing="ij")
    W3 = (rw[:, None, None] * (0.5 * wmq[None, :, None]) * (np.ones(nphi)[None, None, :] / nphi)).ravel()
    st = np.sqrt(1.0 - M3**2)
    ys = np.stack([pc.AX[0]*R3*M3, pc.AX[1]*R3*st*np.cos(P3), pc.AX[2]*R3*st*np.sin(P3)], axis=-1).reshape(-1, 3)
    det = 1.0 - float(pc.BETA @ pc.BETA)
    scale = n_s * pc.QE / (4.0 * np.pi * pc.EPS * pc.C * pc.LENGTH**2 * np.sqrt(det))

    def eval_e_batch(pts):
        out = np.empty_like(pts)
        for i in range(0, len(pts), 64):
            p = pts[i:i+64, None, :] - ys[None, :, :]
            r2 = np.sum(p * p, axis=-1) + (p[..., 0] * pc.BETA[0])**2 / det
            inv_r3 = W3[None, :] / (r2 * np.sqrt(r2))
            out[i:i+64] = scale * np.einsum("bk,bkd->bd", inv_r3, p)
        return out

    u, wu = special.roots_legendre(n_space)
    u = 80.0 * u; wu = 80.0 * wu
    U, V = np.meshgrid(u, u, indexing="ij")
    WA = (wu[:, None] * wu[None, :]).ravel()
    face_x = np.stack([np.full(U.size, 80.0), U.ravel(), V.ravel()], axis=-1)
    face_y = np.stack([U.ravel(), np.full(U.size, 80.0), V.ravel()], axis=-1)
    fac = pc.EPS * pc.C**2 * pc.LENGTH**3

    def power_at(ct):
        ep_x = eval_e_batch(face_x - pc.BETA * ct); em_x = eval_e_batch(face_x + pc.BETA * ct)
        ex = ep_x - em_x; bx = np.cross(pc.BETA, ep_x + em_x)
        px = 2.0 * fac * float(np.dot(WA, ex[:, 1] * bx[:, 2] - ex[:, 2] * bx[:, 1]))
        ep_y = eval_e_batch(face_y - pc.BETA * ct); em_y = eval_e_batch(face_y + pc.BETA * ct)
        ey = ep_y - em_y; by = np.cross(pc.BETA, ep_y + em_y)
        py = 4.0 * fac * float(np.dot(WA, ey[:, 2] * by[:, 0] - ey[:, 0] * by[:, 2]))
        return px + py

    tq, wtq = special.roots_legendre(n_time)
    cum = {float(times_mm[0]): 0.0}
    total = 0.0
    for a, b in zip(times_mm[:-1], times_mm[1:]):
        mid = 0.5 * (a + b); half = 0.5 * (b - a)
        inc = sum(half * w * power_at(mid + half * z) for z, w in zip(tq, wtq))
        total -= inc
        cum[float(b)] = total
    return cum


def spectral_volume_reference(L=160.0, h=2.5, unit_ns=1e12, times_mm=(0.0, 12.0, 24.0, 36.0, 48.0), workers=4):
    """Independent 3D spectral Maxwell volume propagator (CurlEvolution) cross-check."""
    n_out = round(2.0 * L / h)
    det = 1.0 - float(pc.BETA @ pc.BETA)
    far = (np.sqrt(3.0) * L + float(np.max(pc.AX))) / np.sqrt(det)
    cutoff = far + 10.0
    n_fft = ((int(np.ceil((cutoff + L + 25.0) / h)) + 15) // 16) * 16
    k = 2.0 * np.pi * fft.fftfreq(n_fft, h)
    kl = 2.0 * np.pi * fft.rfftfreq(n_fft, h)
    axes = [k[:, None, None], k[None, :, None], kl[None, None, :]]
    ks = np.sqrt((pc.AX[0]*axes[0])**2 + (pc.AX[1]*axes[1])**2 + (pc.AX[2]*axes[2])**2)
    rk = pc.hat_rho(ks)
    bk = pc.BETA[0] * axes[0]
    n2 = axes[0]**2 + axes[1]**2 + axes[2]**2 - bk**2
    g = 0.5 * cutoff**2 * np.sinc(cutoff * np.sqrt(np.maximum(n2, 0.0)) / (2.0 * np.pi))**2 * rk
    scale = unit_ns * pc.QE / (pc.C * pc.EPS * pc.LENGTH**2 * h**3)
    idx = (np.arange(n_out) - n_out // 2) % n_fft
    fields0 = np.zeros((6, n_out, n_out, n_out), dtype=np.float64)
    x1d = np.arange(n_out) * h - L
    cut = smoother(x1d, L)
    taper = cut[:, None, None] * cut[None, :, None] * cut[None, None, :]
    for comp, fidx, sign in [(2, 4, -2.0 * pc.BETA[0]), (1, 5, 2.0 * pc.BETA[0])]:
        sp = -1j * (axes[comp] - pc.BETA[comp] * bk) * g
        sp[n_fft // 2, :, :] = 0.0; sp[:, n_fft // 2, :] = 0.0; sp[:, :, n_fft // 2] = 0.0
        re = fft.irfftn(sp, s=(n_fft, n_fft, n_fft), axes=(0, 1, 2), workers=workers, overwrite_x=True) * scale
        fields0[fidx] = sign * re[np.ix_(idx, idx, idx)] * taper
    evo = CurlEvolution(fields0, h, workers=workers)
    w = simpson_weights(round(160.0 / h) + 1, h)
    lo = round((L - 80.0) / h)
    sl = (slice(lo, lo + len(w)),) * 3
    fac = 0.5 * pc.EPS * pc.C**2 * pc.LENGTH**3
    return {
        float(ct): float(sum(fac * np.einsum("i,j,k,ijk->", w, w, w, f[sl]**2, optimize=True) for f in evo.fields(ct)))
        for ct in times_mm
    }


def direct_all_probes(times_mm, n_s):
    """Exact direct boosted-charge fields at p_pm, q_pm, and r_in."""
    pts = {"p_pos": pc.PROBES[0], "p_neg": pc.PROBES[1],
           "q_pos": PROBE_NEAR_WALL[0], "q_neg": PROBE_NEAR_WALL[1],
           "r_in": PROBE_INTERIOR}
    out = {}
    for ct in times_mm:
        row = {}
        for tag, pt in pts.items():
            ep = pc.direct_e_aniso(pt - pc.BETA * ct, n_s)[0]
            em = pc.direct_e_aniso(pt + pc.BETA * ct, n_s)[0]
            e_ref = (ep - em) * pc.C
            b_ref = np.cross(pc.BETA, ep + em)
            row[f"Ex_{tag}_V_m"] = float(e_ref[0])
            row[f"Bz_{tag}_T"] = float(b_ref[2])
        out[float(ct)] = row
    return out


def extract_extra_probes(run_dir, times_mm, h, dt):
    """Extract q_pm (near-wall) and r_in (interior causal-cutoff) from Fields0.h5."""
    import h5py
    pts = {"q_pos": PROBE_NEAR_WALL[0], "q_neg": PROBE_NEAR_WALL[1], "r_in": PROBE_INTERIOR}
    out = {}
    with h5py.File(run_dir / "Fields0.h5") as f:
        for ct in times_mm:
            grp = f["data"][f"{int(round(ct / dt)):010d}"]
            ex_arr = grp["Ex"][:]
            bz_arr = grp["Bz_m"][:]
            row = {}
            for tag, pt in pts.items():
                row[f"Ex_{tag}_V_m"] = float(pc.C * pc.BUNIT * pc.trilinear(ex_arr, pt, h, pc.dual_axes("Ex")))
                row[f"Bz_{tag}_T"] = float(pc.BUNIT * pc.trilinear(bz_arr, pt, h, pc.dual_axes("Bz_m")))
            out[float(ct)] = row
    return out


def score_6d_tracking(run_dir, L, dt, npart, track_times=(0.0, 12.0, 24.0, 36.0, 48.0)):
    """Score raw & leapfrog-synchronized 6D occupancy via cloud_bounds.py + causal containment."""
    import h5py
    center = [L, L, L, float(pc.P0[0]), float(pc.P0[1]), float(pc.P0[2])]
    axes = [float(v) for v in pc.AX] + [float(v) for v in pc.AP]
    center_arr = np.array(center); axes_arr = np.array(axes)
    containment = []
    histograms = {"raw": {}, "sync": {}}
    scores = {"raw": {}, "sync": {}}
    with h5py.File(run_dir / "TrackParticlesDisordered_positron.h5") as tr:
        for ct in track_times:
            step = int(round(ct / dt))
            grp = tr[f"data/{step:010d}/particles/positron"]
            coords = np.stack([grp[f"{c}/{ax}"][:] for c in ("position", "momentum") for ax in "xyz"], axis=1)
            r_max = float(np.max(np.linalg.norm(coords[:, :3] - L, axis=1)))
            containment.append(dict(ct_mm=float(ct), max_r_mm=r_max, causal_bound_mm=float(20.0 + ct),
                                    strictly_inside=bool(r_max < 20.0 + ct)))
            sync = coords.copy()
            if step > 0:
                p = coords[:, 3:]
                sync[:, :3] -= 0.5 * dt * p / np.sqrt(1.0 + np.sum(p * p, axis=1))[:, None]
            for mode, pts in [("raw", coords), ("sync", sync)]:
                for h_bin in [2, 4, 6]:
                    scaled = (pts - center_arr) / axes_arr * h_bin
                    bins = np.floor(scaled).astype(np.int64)
                    near = np.abs(scaled - np.rint(scaled)) < 1e-10
                    for i, j in np.argwhere(near):
                        bins[i, j] = (F(float(pts[i, j])) - F(str(center[j]))) * h_bin // F(str(axes[j]))
                    bins -= bins.min(axis=0)
                    flat = np.ravel_multi_index(bins.T, bins.max(axis=0) + 1)
                    _, occ = np.unique(flat, return_counts=True)
                    lev, mult = np.unique(occ, return_counts=True)
                    key = f"ct{int(ct)}_h{h_bin}"
                    hist = [lev.tolist(), mult.tolist()]
                    histograms[mode][key] = hist
                    scores[mode][key] = assess(hist, npart, h_bin)
    return dict(containment=containment, histograms=histograms, scores=scores)
