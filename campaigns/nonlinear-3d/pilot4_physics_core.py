"""Core physics, Vico FFT initializer, direct quadrature, and Smilei runner for Slice 4."""
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
import time
import numpy as np
from scipy import fft, special, stats

C = 299792458.0
QE = 1.602176634e-19
EPS = 8.8541878188e-12
ME = 9.1093837139e-31
LENGTH = 1e-3
OMEGA = C / LENGTH
BUNIT = ME * OMEGA / QE
NUNIT = EPS * ME * OMEGA**2 / QE**2 * LENGTH**3
JUNIT = NUNIT * ME * C**2

AX = np.array([20.0, 16.0, 16.0])
P0 = np.array([1.0, 0.0, 0.0])
AP = np.array([0.4, 0.4, 0.4])
NU = 4.5
PROBES = np.array([[55.0, 50.0, 20.0], [-55.0, -50.0, -20.0]])
SMILEI_BIN = Path(os.environ.get("SMILEI_BIN", "smilei"))
SMILEI_PY = os.environ.get("SMILEI_PY", "")


def compute_moments():
    r, wr = special.roots_legendre(96)
    r = 0.5 * (r + 1.0)
    wr = 0.5 * wr
    rw = wr * (1.0 - r**2)**NU * r**2
    rw /= rw.sum()
    mu, wmu = special.roots_legendre(64)
    ww = rw[:, None] * (0.5 * wmu[None, :])
    px = P0[0] + AP[0] * r[:, None] * mu[None, :]
    p2 = (AP[1] * r[:, None])**2 * (1.0 - mu[None, :]**2)
    g = np.sqrt(1.0 + px**2 + p2)
    beta = np.array([float(np.sum(ww * (px / g))), 0.0, 0.0])
    k_mean = float(np.sum(ww * (g - 1.0)))
    g_mean = float(np.sum(ww * g))
    vol_eff = float(np.prod(AX * LENGTH) * 2.0 * np.pi * special.beta(1.5, NU + 1.0))
    return beta, k_mean, g_mean, vol_eff


BETA, K_MEAN, G_MEAN, VOL_EFF = compute_moments()


def hat_rho(k_scaled):
    k = np.asarray(k_scaled, dtype=float)
    out = np.ones_like(k)
    m = k > 1e-5
    km = k[m]
    out[m] = special.gamma(NU + 2.5) * (2.0 / km)**(NU + 1.5) * special.jv(NU + 1.5, km)
    ms = ~m
    out[ms] = 1.0 - (k[ms]**2) / (4.0 * (NU + 2.5)) + (k[ms]**4) / (32.0 * (NU + 2.5) * (NU + 3.5))
    return out


def direct_e_aniso(points, n_s):
    rq, wq = special.roots_legendre(24)
    rq = 0.5 * (rq + 1.0)
    wq = 0.5 * wq
    rw = wq * (1.0 - rq**2)**NU * rq**2
    rw /= rw.sum()
    mq, wmq = special.roots_legendre(20)
    nphi = 24
    phi = np.linspace(0.0, 2.0 * np.pi, nphi, endpoint=False)
    R3, M3, P3 = np.meshgrid(rq, mq, phi, indexing="ij")
    W3 = (rw[:, None, None] * (0.5 * wmq[None, :, None]) * (np.ones(nphi)[None, None, :] / nphi)).ravel()
    st = np.sqrt(1.0 - M3**2)
    y = np.stack([AX[0]*R3*M3, AX[1]*R3*st*np.cos(P3), AX[2]*R3*st*np.sin(P3)], axis=-1).reshape(-1, 3)
    det = 1.0 - float(BETA @ BETA)
    scale = n_s * QE / (4.0 * np.pi * EPS * C * LENGTH**2 * np.sqrt(det))
    out = []
    for pt in np.atleast_2d(points):
        v = pt - y
        r2 = (v * v).sum(axis=1) + (v @ BETA)**2 / det
        out.append(scale * ((W3 / r2**1.5) @ v))
    return np.asarray(out)


def direct_pair_probes(times_mm, n_s):
    res = {}
    for ct in times_mm:
        row = {}
        for tag, pt in [("pos", PROBES[0]), ("neg", PROBES[1])]:
            ep = direct_e_aniso(pt - BETA * ct, n_s)[0]
            em = direct_e_aniso(pt + BETA * ct, n_s)[0]
            e_ref = (ep - em) * C
            b_ref = np.cross(BETA, ep + em)
            row[f"Ex_{tag}_V_m"] = float(e_ref[0])
            row[f"Bz_{tag}_T"] = float(b_ref[2])
        res[float(ct)] = row
    return res
"""Append Yee Vico initializer, Boris loading, Smilei launcher, and reduction."""
from scipy import ndimage


def vico_e_aniso_shifted(L, h, guard, n_s, workers=4):
    """Compute E_aniso (T = E/c) on oversampled grid and evaluate exact Yee dual B faces."""
    # Oversample at d_sub = h / 2 so every integer and half-cell Yee face is an EXACT node!
    d = h / 2.0
    n_cells = round(2.0 * L / h)
    det = 1.0 - float(BETA @ BETA)
    max_coord = L + (guard + 1) * h
    far = (np.sqrt(3.0) * max_coord + float(np.max(AX))) / np.sqrt(det)
    cutoff = far + 10.0
    min_side = cutoff + max_coord + float(np.max(AX)) + 5.0
    n_fft = int(np.ceil(min_side / d))
    n_fft = ((n_fft + 15) // 16) * 16
    k = 2.0 * np.pi * fft.fftfreq(n_fft, d)
    kl = 2.0 * np.pi * fft.rfftfreq(n_fft, d)
    axes = [k[:, None, None], k[None, :, None], kl[None, None, :]]
    k_scaled = np.sqrt((AX[0]*axes[0])**2 + (AX[1]*axes[1])**2 + (AX[2]*axes[2])**2)
    rho_k = hat_rho(k_scaled)
    bk = BETA[0] * axes[0]
    norm2 = axes[0]**2 + axes[1]**2 + axes[2]**2 - bk**2
    g = 0.5 * cutoff**2 * np.sinc(cutoff * np.sqrt(np.maximum(norm2, 0.0)) / (2.0 * np.pi))**2 * rho_k
    scale = n_s * QE / (C * EPS * LENGTH**2 * d**3)
    # Build E_y and E_z on the oversampled grid (since B_x=0, B_y=-2*beta*E_z, B_z=+2*beta*E_y)
    # Smilei dual indices: coord = h*(idx - 0.5*dual) - L = d*(2*idx - dual - n_cells)
    idx_1d = np.arange(-guard, n_cells + guard + 1)
    primal_sub = (2 * idx_1d - n_cells) % n_fft
    dual_sub = (2 * idx_1d - 1 - n_cells) % n_fft
    # Also retain inner spline table on [-25, 25] mm for particle Boris half-step!
    r_in = int(np.ceil(26.0 / d))
    in_sub = np.arange(-r_in, r_in + 1) % n_fft
    b_yee = {"Bx": np.zeros((len(idx_1d),) * 3, dtype=np.float64)}
    b_inner = np.zeros((3, 2 * r_in + 1, 2 * r_in + 1, 2 * r_in + 1), dtype=np.float64)
    for comp, b_name, sign, b_axis in [(2, "By", -2.0 * BETA[0], 1), (1, "Bz", 2.0 * BETA[0], 2)]:
        spec = -1j * (axes[comp] - BETA[comp] * bk) * g
        spec[n_fft // 2, :, :] = 0.0
        spec[:, n_fft // 2, :] = 0.0
        spec[:, :, n_fft // 2] = 0.0
        real = fft.irfftn(spec, s=(n_fft, n_fft, n_fft), axes=(0, 1, 2), workers=workers, overwrite_x=True) * scale
        # B_i is primal along i and dual along the other two axes!
        sel = [primal_sub if a == b_axis else dual_sub for a in range(3)]
        b_yee[b_name] = sign * real[np.ix_(*sel)]
        b_inner[b_axis] = sign * real[np.ix_(in_sub, in_sub, in_sub)]
        del spec, real
    return b_yee, (d, r_in, b_inner)


def boris_push(p, e, b, dt):
    minus = p + 0.5 * dt * e
    t = (0.5 * dt / np.sqrt(1.0 + np.sum(minus * minus, axis=-1)))[..., None] * b
    s = 2.0 * t / (1.0 + np.sum(t * t, axis=-1))[..., None]
    return minus + np.cross(minus + np.cross(minus, t), s) + 0.5 * dt * e


def load_pair_particles(L, dt, n_s, count, seed, inner_table):
    d, r_in, b_inner = inner_table
    exp = count.bit_length() - 1
    assert (1 << exp) == count
    u = stats.qmc.Sobol(7, scramble=True, seed=seed).random_base2(exp)
    dirs = special.ndtri(u[:, :6])
    rad = np.sqrt(special.betaincinv(3.0, 4.0, u[:, 6]))
    ball = dirs * (rad / np.linalg.norm(dirs, axis=1))[:, None]
    x = ball[:, :3] * AX
    p_rel = ball[:, 3:] * AP
    # Interpolate B(0) at x via cubic spline
    coord = x.T / d + r_in
    b_at_x = np.stack([ndimage.map_coordinates(b_inner[i], coord, order=3, mode="nearest") for i in range(3)], axis=-1)
    w = n_s / (NUNIT * count)
    out = {}
    for sign, label in [(1.0, "positron"), (-1.0, "electron")]:
        p0 = sign * P0 + sign * p_rel
        p_half = boris_push(p0, np.zeros_like(x), sign * b_at_x / BUNIT, -0.5 * dt)
        out[f"x_{label}"] = np.ascontiguousarray(np.vstack([(x + L).T, np.full(count, w)]))
        out[f"p_{label}"] = np.ascontiguousarray(p_half.T)
    return out


def run_smilei_blocking(run_dir, deck_path, timeout_sec=600, omp_threads=1):
    """Run Smilei using blocking proc.wait() + watchdog timer (zero polling quantization)."""
    env = os.environ | {
        "OMP_NUM_THREADS": str(omp_threads),
        "OPENBLAS_NUM_THREADS": "1",
        "PYTHONNOUSERSITE": "1",
        "PYTHONPATH": SMILEI_PY,
        "PILOT_RUN": str(run_dir.resolve()),
    }
    log_path = run_dir / "run.log"
    t0 = time.perf_counter()
    with log_path.open("w") as logf:
        proc = subprocess.Popen([str(SMILEI_BIN), str(deck_path)], cwd=run_dir, env=env,
                                stdout=logf, stderr=subprocess.STDOUT)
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
    index = (point + 80.0) / h + 0.5 * np.asarray(dual)
    lower = np.floor(index).astype(int)
    w = index - lower
    total = 0.0
    for step in np.ndindex(2, 2, 2):
        total += np.prod(np.where(step, w, 1.0 - w)) * field[tuple(lower + step)]
    return float(total)


def read_scalars(path):
    lines = path.read_text().splitlines()
    header = [line.split()[1:] for line in lines if line.startswith("#")][-1]
    data = np.loadtxt(path)
    return {name: data[:, i] for i, name in enumerate(header)}


def reduce_smilei_run(run_dir):
    cfg = json.loads((run_dir / "input.json").read_text())
    h, dt, cT, diag_dt = cfg["h"], cfg["dt"], cfg["cT"], cfg["diag_dt"]
    s = read_scalars(run_dir / "scalars.txt")
    n_times = int(round(cT / diag_dt)) + 1
    nbox = round(160.0 / h)
    rows = []
    import h5py
    with h5py.File(run_dir / "Fields0.h5") as fields:
        for j in range(n_times):
            ct = j * diag_dt
            idx = int(round(ct / dt))
            grp = fields["data"][f"{idx:010d}"]
            u_e = u_b = 0.0
            row = {"light_mm": float(ct)}
            for name in ["Ex", "Ey", "Ez", "Bx_m", "By_m", "Bz_m"]:
                arr = grp[name][:]
                assert arr.shape == (nbox + 1,) * 3
                en = 0.5 * JUNIT * (h**3) * integral_square(arr, dual_axes(name))
                if name[0] == "E":
                    u_e += en
                else:
                    u_b += en
                if name == "Ex":
                    for tag, pt in zip(["pos", "neg"], PROBES):
                        row[f"Ex_{tag}_V_m"] = C * BUNIT * trilinear(arr, pt, h, dual_axes(name))
                if name == "Bz_m":
                    for tag, pt in zip(["pos", "neg"], PROBES):
                        row[f"Bz_{tag}_T"] = BUNIT * trilinear(arr, pt, h, dual_axes(name))
            km = float(s["Ukin"][idx]) * JUNIT
            kp = float(s["Ukin"][idx + 1]) * JUNIT
            k_mid = 0.5 * (km + kp)
            row.update(
                K_J=k_mid,
                U_E_J=u_e,
                U_B_J=u_b,
                U_D_J=u_e + u_b,
                H_J=k_mid + u_e + u_b,
                U_global_E_J=float(s["Uelm_Ex"][idx] + s["Uelm_Ey"][idx] + s["Uelm_Ez"][idx]) * JUNIT,
                U_global_B_J=float(s["Uelm_Bx_m"][idx] + s["Uelm_By_m"][idx] + s["Uelm_Bz_m"][idx]) * JUNIT,
                Ukin_bnd_J=float(s["Ukin_bnd"][idx]) * JUNIT,
            )
            rows.append(row)
    # Discrete div(B) and charge neutrality checks at t=0
    with h5py.File(run_dir / "Fields0.h5") as f0, h5py.File(run_dir / "Fields1.h5") as f1:
        s0 = f0["data/0000000000"]
        s1 = f1["data/0000000000"]
        bc = (slice(1, None),) * 3
        div_b = 0.0
        b2 = 0.0
        for i, name in enumerate(["Bx_m", "By_m", "Bz_m"]):
            minus = list(bc); minus[i] = slice(None, -1)
            v = s0[name][bc]
            div_b = div_b + (v - s0[name][tuple(minus)]) / h
            b2 += float(np.sum(v * v))
        rho0 = s1["Rho"][:]
        checks = dict(
            magnetic_h_div_L2_over_B_L2=float(h * np.linalg.norm(div_b) / np.sqrt(b2)) if b2 > 0 else 0.0,
            max_abs_rho0=float(np.max(np.abs(rho0))),
            max_particle_loss_J=float(np.max(np.abs(s["Ukin_bnd"])) * JUNIT),
            N_pos_0=float(s["Dens_positron"][0] * NUNIT),
            N_ele_0=float(s["Dens_electron"][0] * NUNIT),
        )
    return rows, checks
