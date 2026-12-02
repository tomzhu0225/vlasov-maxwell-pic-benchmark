"""Experiment 1: Quasi-neutral relativistic beam-plasma two-stream instability (1D1V, wp*T=36)."""
from fractions import Fraction as F
import json
from pathlib import Path
import shutil
import time
import numpy as np
from scipy.special import betainc, betaincinv
from scipy.stats import qmc

from common_audit import (
    PAPER_ROOT, SMILEI_BIN, SMILEI_SHA256_EXPECTED,
    parse_scalars, run_smilei, score_general_histogram, score_stream_exact, sha256_file,
)
import sys
sys.path.insert(0, str(PAPER_ROOT / "phase-space-audit"))
from eulerian import translate

HERE = Path(__file__).resolve().parent
L_BOX = F(6)
PMIN, PMAX = F(-2), F(9, 2)  # [-2.0, 4.5] wide enough for zero boundary leakage
N_BEAM = F(1, 5)
N_BG = F(4, 5)
P_BEAM = 2.0
W_BEAM = F(7, 20)   # 0.35
W_BG = F(1, 4)      # 0.25
EPS_SEED = 0.05
T_END = 36.0
TIMES = [0, 4, 8, 12, 16, 20, 24, 28, 32, 36]
V_BEAM = P_BEAM / np.sqrt(1.0 + P_BEAM**2)
V_BG = -(float(N_BEAM) / float(N_BG)) * V_BEAM
P_BG = float(V_BG / np.sqrt(1.0 - V_BG**2))


def init_eulerian_species(nx, np_, p0, w_val, eps, n_val):
    dx = float(L_BOX) / nx
    dp = float(PMAX - PMIN) / np_
    x = (np.arange(nx) + 0.5) * dx
    edges = float(PMIN) + np.arange(np_ + 1) * dp
    f = np.zeros((nx, np_))
    nodes, weights = np.polynomial.legendre.leggauss(12)
    for node, weight in zip(nodes, weights):
        drift = p0 + eps * np.sin(2.0 * np.pi * (x + node * dx / 2.0) / float(L_BOX))
        y = np.clip((edges[None, :] - drift[:, None] + w_val) / (2.0 * w_val), 0.0, 1.0)
        cdf = betainc(4, 4, y)
        tail = betainc(4, 4, 1.0 - y)
        frac = np.where(y[:, :-1] > 0.5, -np.diff(tail), np.diff(cdf))
        f += (weight / 2.0) * (n_val / dp) * frac
    return f


def run_eulerian(nx, np_, dt, limiter, exact_score=True):
    dx = float(L_BOX) / nx
    dp = float(PMAX - PMIN) / np_
    p = float(PMIN) + (np.arange(np_) + 0.5) * dp
    vel = p / np.sqrt(1.0 + p * p)
    kin = np.sqrt(1.0 + p * p) - 1.0
    wave = 2.0 * np.pi * np.fft.rfftfreq(nx, dx)
    wave[0] = 1.0
    if nx % 2 == 0:
        wave[-1] = 1.0

    def electric(fb, fbg):
        rho = np.fft.rfft(1.0 - dp * np.sum(fb + fbg, axis=1))
        rho[0] = 0.0
        if nx % 2 == 0:
            rho[-1] = 0.0
        return np.fft.irfft(rho / (1j * wave), n=nx)

    fb = init_eulerian_species(nx, np_, P_BEAM, float(W_BEAM), EPS_SEED, float(N_BEAM))
    fbg = init_eulerian_species(nx, np_, P_BG, float(W_BG), 0.0, float(N_BG))
    cell_area = (L_BOX / nx) * ((PMAX - PMIN) / np_)
    supp_area = 2 * W_BEAM * L_BOX
    mass_scale = cell_area / (N_BEAM * L_BOX)
    nsteps = round(T_END / dt)
    cadence = round(4.0 / dt)
    snaps = {}
    t0 = time.perf_counter()
    for step in range(nsteps + 1):
        if step % cadence == 0:
            t_val = round(step * dt)
            e = electric(fb, fbg)
            uk = float(dp * np.mean((fb + fbg) @ kin))
            uk_b = float(dp * np.mean(fb @ kin))
            ue = float(np.mean(e * e) / 2.0)
            if exact_score:
                sc = score_stream_exact(fb, mass_scale, cell_area, supp_area)
            else:
                ord_f = np.sort((fb * float(mass_scale)).ravel())[::-1]
                k_a = np.arange(1, len(ord_f) + 1)
                s_a = np.minimum(1.0, k_a * float(cell_area / supp_area))
                cap_a = (35*s_a - 35*s_a**3 + 21*s_a**5 - 5*s_a**7) / 16.0
                ex_f = float(np.max(np.cumsum(ord_f) - cap_a))
                sc = dict(k=0, measured=0.0, upper=0.0, excess=max(0.0, ex_f), excess_frac="", flagged=int(ex_f > 0.005))
            snaps[t_val] = dict(
                fb=fb.copy(), e=e.copy(), ukin=uk, ukin_beam=uk_b, uelm=ue,
                utot=uk + ue, peak_ex=float(np.max(np.abs(e))),
                mass_err=float(abs(np.sum(fb) * dx * dp / (float(N_BEAM) * float(L_BOX)) - 1.0)),
                edge_max=float(max(np.max(np.abs(fb[:, [0, -1]])), np.max(np.abs(fbg[:, [0, -1]])))),
                min_f=float(np.min(fb)), max_f_ratio=float(np.max(fb) / (float(N_BEAM) * 35.0 / (32.0 * float(W_BEAM)))),
                **sc,
            )
        if step == nsteps:
            break
        fb = translate(fb, (dt / 2.0) * vel / dx, 0, limiter)
        fbg = translate(fbg, (dt / 2.0) * vel / dx, 0, limiter)
        e = electric(fb, fbg)
        fb = translate(fb, -dt * e / dp, 1, limiter)
        fbg = translate(fbg, -dt * e / dp, 1, limiter)
        fb = translate(fb, (dt / 2.0) * vel / dx, 0, limiter)
        fbg = translate(fbg, (dt / 2.0) * vel / dx, 0, limiter)
    return snaps, time.perf_counter() - t0


SMILEI_1D_DECK = '''import json, numpy as np
from pathlib import Path
cfg = json.loads(Path("cfg.json").read_text())
Main(geometry="1Dcartesian", interpolation_order=2, cell_length=[cfg["L"]/cfg["nx"]],
     grid_length=[cfg["L"]], number_of_patches=[4], timestep=cfg["dt"], simulation_time=cfg["T"],
     EM_boundary_conditions=[["periodic"]], solve_poisson=False, print_every=128, random_seed=891)
Vectorization(mode="off")
with np.load("markers.npz") as m:
    opts = {} if cfg["merge_bins"] == 0 else dict(
        merging_method="vranic_cartesian", merge_every=cfg["merge_every"],
        merge_min_packet_size=4, merge_max_packet_size=32, merge_min_particles_per_cell=8,
        merge_momentum_cell_size=[cfg["merge_bins"], 1, 1], merge_accumulation_correction=False)
    Species(name="beam", mass=1., charge=-1., pusher="boris",
            position_initialization=m["pos_b"].copy(), momentum_initialization=m["mom_b"].copy(),
            boundary_conditions=[["periodic"]], **opts)
    Species(name="bg", mass=1., charge=-1., pusher="boris",
            position_initialization=m["pos_bg"].copy(), momentum_initialization=m["mom_bg"].copy(),
            boundary_conditions=[["periodic"]])
Species(name="ion", mass=1836., charge=1., position_initialization="regular",
        momentum_initialization="cold", number_density=1., particles_per_cell=8,
        time_frozen=1000., boundary_conditions=[["periodic"]])
DiagParticleBinning(deposited_quantity="weight", species=["beam"], every=64,
                    axes=[["x", 0., cfg["L"], 64], ["px", -2.0, 4.5, 160]])
DiagScalar(every=16, precision=16, vars=["Ukin", "Uelm", "Ukin_beam", "Ntot_beam", "Dens_beam"])
DiagFields(every=64, fields=["Ex"])
'''


def sample_1d_species(count, p0, w_val, eps, n_val, seed):
    u = qmc.Sobol(2, scramble=True, seed=seed).random_base2(count.bit_length() - 1)
    x = (np.argsort(np.argsort(u[:, 0])) + 0.5) * (float(L_BOX) / count)
    drift = p0 + eps * np.sin(2.0 * np.pi * x / float(L_BOX))
    p = drift + w_val * (2.0 * betaincinv(4, 4, u[:, 1]) - 1.0)
    pos = np.ascontiguousarray(np.vstack([x, np.full(count, n_val * float(L_BOX) / count)]))
    mom = np.ascontiguousarray(np.vstack([p, np.zeros(count), np.zeros(count)]))
    return pos, mom


def run_smilei_arm(work_dir: Path, label: str, ppc_beam: int, seed: int, merge_bins: int = 0):
    d = work_dir / label
    if d.exists():
        shutil.rmtree(d)
    d.mkdir(parents=True)
    nx = 64
    dt = 0.0625
    n_b_part = nx * ppc_beam
    n_bg_part = nx * max(256, ppc_beam)  # well-resolved background return plasma
    pos_b, mom_b = sample_1d_species(n_b_part, P_BEAM, float(W_BEAM), EPS_SEED, float(N_BEAM), seed)
    pos_bg, mom_bg = sample_1d_species(n_bg_part, P_BG, float(W_BG), 0.0, float(N_BG), seed + 17)
    np.savez(d / "markers.npz", pos_b=pos_b, mom_b=mom_b, pos_bg=pos_bg, mom_bg=mom_bg)
    (d / "cfg.json").write_text(json.dumps(dict(L=float(L_BOX), nx=nx, dt=dt, T=T_END,
                                                merge_bins=merge_bins, merge_every=16)))
    (d / "deck.py").write_text(SMILEI_1D_DECK)
    wall = run_smilei(d / "deck.py", d, omp_threads=1)
    sc = parse_scalars(d / "scalars.txt")
    utot = sc["Ukin"] + sc["Uelm"]
    edrift = float(np.max(np.abs(utot - utot[0]) / utot[0]))
    ue_max = float(np.max(sc["Uelm"]))
    ue_frac = ue_max / float(utot[0])
    # Score beam histograms on fine (64x160) and pooled (32x80) grids!
    supp_area = 2 * W_BEAM * L_BOX
    fine_area = (L_BOX / 64) * ((PMAX - PMIN) / 160)
    pool_area = (L_BOX / 32) * ((PMAX - PMIN) / 80)
    fine_peaks = []; pool_peaks = []; peak_ex_arr = []
    import h5py
    with h5py.File(d / "ParticleBinning0.h5") as hb, h5py.File(d / "Fields0.h5") as hf:
        for t_idx, t_val in enumerate(TIMES):
            step = 64 * t_idx
            raw = hb[f"timestep{step:08d}"][:]  # deposited weight per cell; sum == N_BEAM * L_BOX
            if merge_bins == 0:
                cnts = np.rint(raw * (n_b_part / (float(N_BEAM) * float(L_BOX)))).astype(np.uint64)
                assert int(cnts.sum()) == n_b_part
                sf = score_stream_exact(cnts, F(1, n_b_part), fine_area, supp_area)
                sp = score_stream_exact(cnts.reshape(32, 2, 80, 2).sum(axis=(1, 3)), F(1, n_b_part), pool_area, supp_area)
            else:
                sf = score_stream_exact(raw, F(1, N_BEAM * L_BOX), fine_area, supp_area)
                sp = score_stream_exact(raw.reshape(32, 2, 80, 2).sum(axis=(1, 3)), F(1, N_BEAM * L_BOX), pool_area, supp_area)
            fine_peaks.append((t_val, sf))
            pool_peaks.append((t_val, sp))
            peak_ex_arr.append(float(np.max(np.abs(hf[f"data/{step:010d}/Ex"][:]))))
    t_f, best_f = max(fine_peaks, key=lambda x: x[1]["excess"])
    t_p, best_p = max(pool_peaks, key=lambda x: x[1]["excess"])
    return dict(
        label=label, ppc_beam=ppc_beam, merge_bins=merge_bins, wall_s=round(wall, 3),
        n_end=int(sc["Ntot_beam"][-1]), ue_frac=ue_frac, edrift=edrift,
        peak_ex=max(peak_ex_arr), fine_t0=fine_peaks[0][1]["excess"],
        fine_max=best_f["excess"], fine_t=t_f, fine_k=best_f["k"], fine_flagged=best_f["flagged"],
        pool_max=best_p["excess"], pool_t=t_p, pool_flagged=best_p["flagged"],
        peak_ex_trace=peak_ex_arr,
    )


def cross_check_score_histogram(fb: np.ndarray, nx: int, np_: int):
    """Cross-check exact integer stream_profile witness against phase-space-audit/score_histogram.py."""
    cell_area = (L_BOX / nx) * ((PMAX - PMIN) / np_)
    supp_area = 2 * W_BEAM * L_BOX
    mass_scale = cell_area / (N_BEAM * L_BOX)
    sc = score_stream_exact(fb, mass_scale, cell_area, supp_area)
    # Build exact single-level reference spec for score_histogram.py at optimal s = min(1, k*cell_area/supp_area)
    s = min(F(1), F(sc["k"]) * cell_area / supp_area)
    lam = F(35, 16) * (F(1) - s * s)**3 / supp_area
    # Exact excess above lam: C(s) - lam * (s * supp_area) = C(s) - s * (35/16)*(1-s^2)^3
    c_val = s * (35 + s * s * (-35 + s * s * (21 - 5 * s * s))) / 16
    ex_cap = c_val - lam * (s * supp_area)
    ordered = np.sort(fb.ravel())[::-1]
    top_mass = sum(F(*float(v).as_integer_ratio()) * mass_scale for v in ordered[:sc["k"]])
    spec = dict(total_mass="1", excess_caps=[dict(level=str(lam), excess_upper=str(ex_cap))])
    cells = [dict(id="witness_union", volume=str(F(sc["k"]) * cell_area), mass_lower=str(top_mass))]
    res = score_general_histogram(spec, cells)
    assert F(res["excess_lower"]) == F(sc["excess_frac"]), "score_histogram.py mismatch!"
    return dict(level=str(lam), excess_lower=res["excess_lower"], fraction=float(F(res["fraction_of_total"])))


def run_all(work_dir: Path):
    assert sha256_file(SMILEI_BIN) == SMILEI_SHA256_EXPECTED, "Smilei SHA-256 mismatch"
    eul_dir = work_dir / "exp1"
    if eul_dir.exists():
        shutil.rmtree(eul_dir)
    eul_dir.mkdir(parents=True)
    # High-res converged reference (256x640, dt=0.015625, MC)
    ref_snaps, ref_wall = run_eulerian(256, 640, 0.015625, "mc", exact_score=False)
    ref_peak_ue = max(s["uelm"] for s in ref_snaps.values())
    ref_peak_ex = max(s["peak_ex"] for s in ref_snaps.values())

    eulerian_rows = []
    sb_witness = None
    for nx, np_, dt in [(64, 160, 0.0625), (128, 320, 0.03125)]:
        for lim in ["superbee", "mc"]:
            snaps, wall = run_eulerian(nx, np_, dt, lim)
            t_pk = max(snaps, key=lambda t: snaps[t]["excess"])
            pk = snaps[t_pk]
            # Physical error vs converged reference (coarse-grained onto same mesh)
            fx, fp = 256 // nx, 640 // np_
            l1_errs = []
            for t in TIMES:
                ref_c = ref_snaps[t]["fb"].reshape(nx, fx, np_, fp).mean(axis=(1, 3))
                dx = float(L_BOX) / nx; dp = float(PMAX - PMIN) / np_
                l1_errs.append(float(np.sum(np.abs(snaps[t]["fb"] - ref_c)) * dx * dp / (float(N_BEAM) * float(L_BOX))))
            ut0 = snaps[0]["utot"]
            edrift = max(abs(s["utot"] - ut0) / ut0 for s in snaps.values())
            ue_max = max(s["uelm"] for s in snaps.values())
            row = dict(
                solver=f"eulerian_{lim}", mesh=f"{nx}x{np_}", wall_s=round(wall, 3),
                ue_frac=ue_max / ut0, ue_rel_err=abs(ue_max - ref_peak_ue) / ref_peak_ue,
                peak_ex_rel_err=abs(max(s["peak_ex"] for s in snaps.values()) - ref_peak_ex) / ref_peak_ex,
                l1_beam_t28=l1_errs[TIMES.index(28)], l1_beam_max=max(l1_errs),
                edrift=edrift, mass_err=max(s["mass_err"] for s in snaps.values()),
                edge_max=max(s["edge_max"] for s in snaps.values()),
                min_f=min(s["min_f"] for s in snaps.values()),
                max_f_ratio=max(s["max_f_ratio"] for s in snaps.values()),
                eq3_excess=pk["excess"], eq3_t=t_pk, eq3_k=pk["k"],
                eq3_measured=pk["measured"], eq3_upper=pk["upper"], flagged=pk["flagged"],
            )
            eulerian_rows.append(row)
            if lim == "superbee" and nx == 64:
                sb_witness = cross_check_score_histogram(pk["fb"], nx, np_)

    smilei_rows = []
    for label, ppc, mb in [
        ("ppc16", 16, 0), ("ppc64", 64, 0), ("ppc256", 256, 0), ("ppc1024", 1024, 0),
    ]:
        r = run_smilei_arm(eul_dir, label, ppc, seed=4171, merge_bins=mb)
        r["ue_rel_err_vs_ref"] = abs(r["ue_frac"] - ref_peak_ue / ref_snaps[0]["utot"]) / (ref_peak_ue / ref_snaps[0]["utot"])
        r["peak_ex_rel_err_vs_ref"] = abs(r["peak_ex"] - ref_peak_ex) / ref_peak_ex
        smilei_rows.append(r)

    out = dict(
        physics=dict(L=float(L_BOX), omega_p_T=T_END, n_beam=float(N_BEAM), p_beam=P_BEAM,
                     gamma_beam=float(np.sqrt(1 + P_BEAM**2)), p_bg=P_BG, eps_seed=EPS_SEED),
        ref_eulerian=dict(mesh="256x640", wall_s=round(ref_wall, 3), ue_frac=ref_peak_ue / ref_snaps[0]["utot"],
                          peak_ex=ref_peak_ex, eq3_max=max(s["excess"] for s in ref_snaps.values())),
        score_histogram_crosscheck=sb_witness,
        eulerian=eulerian_rows,
        smilei=smilei_rows,
    )
    (HERE / "exp1_results.json").write_text(json.dumps(out, indent=2) + "\n")
    return out


if __name__ == "__main__":
    res = run_all(HERE / "work_runs")
    print("REF:", res["ref_eulerian"])
    print("CROSSCHECK:", res["score_histogram_crosscheck"])
    for r in res["eulerian"]:
        print("EUL:", r["solver"], r["mesh"], f"ue={r['ue_frac']:.4f} edrift={r['edrift']:.5f} max_f={r['max_f_ratio']:.4f} eq3={r['eq3_excess']:.5f}(t={r['eq3_t']},flag={r['flagged']}) L1_max={r['l1_beam_max']:.4f}")
    for r in res["smilei"]:
        print("SMI:", f"{r['label']:14s}", f"wall={r['wall_s']:.2f}s ue={r['ue_frac']:.4f} edrift={r['edrift']:.5f} Nend={r['n_end']:5d} fine={r['fine_max']:.5f}(flag={r['fine_flagged']}) pool={r['pool_max']:.5f}(flag={r['pool_flagged']}) ue_err={r['ue_rel_err_vs_ref']:.4f}")
