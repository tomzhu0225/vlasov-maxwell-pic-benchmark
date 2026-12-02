#!/usr/bin/env python3
"""Smilei v5.1 2D2V quasi-neutral relativistic EM Weibel with Lorentz-boosted 2D Maxwell-Juttner beams.
Phase space (x, y, p_x, p_y) is exactly Liouville (p_z = 0, TE fields Ex, Ey, Bz only).
Initial beam_pos law: uniform (x,y) x boosted 2D MJ, f ~ exp(-alpha*gamma_rest(p)) ->
capacity PlasmaOccupancyExt.maxwell_juttner_2d_cap with Gamma = sqrt(1 + V/(pi*gamma_b*Lx*Ly))."""
from __future__ import annotations
import argparse, json, math
from pathlib import Path
import numpy as np
from scipy.stats import qmc
from mpmath import iv
from pic_common import RUNS, SMILEI, run_watchdog, smilei_env, smilei_scalars, rel_l2, bin_keys, sha256
from outward_caps import iv_exact, iv_lo_f64, iv_hi_f64, score_binned_weights, certified_marker_floor

LX = LY = 6.0; NXC = 32; DX = LX / NXC; DT = 0.45 * DX / math.sqrt(2.0); NSTEPS = 400; DIAG = 200
UB = math.sqrt(3.0); GB = math.sqrt(1.0 + UB**2); BETAB = UB / GB; ALPHA = 8.0
NXB = 6; DPX, DPY = 0.25, 0.50
V_IV = (iv_exact(LX / NXB) * iv_exact(LY / NXB) * iv_exact(DPX) * iv_exact(DPY)) / (
    iv.pi * iv_exact(GB) * iv_exact(LX) * iv_exact(LY))
ALPHA_IV = iv_exact(ALPHA)
MERGE = {
    "vranic_gen": "merging_method='vranic_cartesian', merge_every=40, merge_min_particles_per_cell=16, "
                  "merge_max_packet_size=4, merge_min_packet_size=4, merge_momentum_cell_size=[4, 4, 1]",
    "vranic_agg": "merging_method='vranic_cartesian', merge_every=20, merge_min_particles_per_cell=4, "
                  "merge_max_packet_size=8, merge_min_packet_size=4, merge_momentum_cell_size=[2, 2, 1]",
}


def sample_boosted_mj2d(n: int, sign: float, seed: int):
    """Exact sampler: inverse CDF of gamma*exp(-alpha*gamma) on [1,inf) (Newton), isotropic angle,
    then Zenitani volume-transform boost along +-y (flip p_y' w.p. max(0,-sign*beta*v_y'))."""
    u = qmc.Sobol(d=5, scramble=True, seed=seed).random_base2(int(math.ceil(math.log2(n))))[:n]
    ug = np.clip(u[:, 2], 1e-12, 1.0 - 1e-12)
    g = 1.0 - np.log1p(-ug) / ALPHA
    for _ in range(30):
        f = 1.0 - (1.0 + ALPHA * g) / (1.0 + ALPHA) * np.exp(-ALPHA * (g - 1.0)) - ug
        g = np.maximum(1.0, g - f / (ALPHA**2 / (1.0 + ALPHA) * g * np.exp(-ALPHA * (g - 1.0))))
    p = np.sqrt(np.maximum(0.0, g * g - 1.0)); th = 2.0 * math.pi * u[:, 3]
    pxr, pyr = p * np.cos(th), p * np.sin(th)
    pyr = np.where(u[:, 4] < -sign * BETAB * pyr / g, -pyr, pyr)
    return u[:, 0] * LX, u[:, 1] * LY, pxr, GB * (pyr + sign * BETAB * g)


def namelist(merge: str) -> str:
    extra = (", " + merge) if merge else ""
    return f"""import math, numpy as np
d = np.load("init.npz")
Lx, Ly = {LX}, {LY}
Main(geometry="2Dcartesian", interpolation_order=2, cell_length=[{DX!r}, {DX!r}], grid_length=[Lx, Ly],
     number_of_patches=[4, 4], timestep={DT!r}, simulation_time={(NSTEPS + 0.25) * DT!r},
     EM_boundary_conditions=[["periodic"], ["periodic"]], random_seed=4171)
ExternalField(field="Bz", profile=lambda x, y: 0.04*math.sin(2*math.pi*x/Lx) + 0.015*math.sin(2*math.pi*x/Lx)*math.cos(2*math.pi*y/Ly))
w0 = float(d["w0"])
for nm, s in (("beam_pos", "p"), ("beam_neg", "m")):
    n = len(d["x" + s])
    Species(name=nm, position_initialization=np.vstack([d["x"+s], d["y"+s], np.full(n, w0)]),
            momentum_initialization=np.vstack([d["px"+s], d["py"+s], np.zeros(n)]),
            mass=1.0, charge=-1.0, boundary_conditions=[["periodic"], ["periodic"]]{extra})
Species(name="ions", position_initialization="regular", momentum_initialization="cold", particles_per_cell=4,
        mass=1836.0, charge=1.0, number_density=1.0, time_frozen=1e9, boundary_conditions=[["periodic"], ["periodic"]])
DiagScalar(every=10)
DiagFields(every={DIAG}, fields=["Ex", "Ey", "Bz"])
DiagTrackParticles(species="beam_pos", every={DIAG}, attributes=["x", "y", "px", "py", "pz", "w"])
"""


def score(x, y, px, py, w) -> dict:
    keys = bin_keys([x, y, px, py], [LX / NXB, LY / NXB, DPX, DPY], [LX, LY, None, None])
    return score_binned_weights(w, keys, "maxwell_juttner_2d", V_IV, ALPHA_IV)


def run_arm(tag: str, ppc: int, seed: int = 0, merge: str | None = None) -> dict:
    d = RUNS / "smilei2d" / tag
    d.mkdir(parents=True, exist_ok=True)
    n = ppc * NXC * NXC
    xp, yp, pxp, pyp = sample_boosted_mj2d(n, +1.0, 1001 + seed)
    xm, ym, pxm, pym = sample_boosted_mj2d(n, -1.0, 2002 + seed)
    np.savez(d / "init.npz", xp=xp, yp=yp, pxp=pxp, pyp=pyp, xm=xm, ym=ym, pxm=pxm, pym=pym,
             w0=0.5 * LX * LY / n)
    (d / "namelist.py").write_text(namelist(MERGE[merge] if merge else ""))
    wall, _, _ = run_watchdog([str(SMILEI), "namelist.py"], d, smilei_env())
    sc_t = smilei_scalars(d)
    import h5py
    with h5py.File(d / "TrackParticlesDisordered_beam_pos.h5", "r") as f:
        steps = sorted(f["data"].keys(), key=int)
        assert int(steps[-1]) == NSTEPS, steps
        snap = []
        for s in (steps[0], steps[-1]):
            g = f["data"][s]["particles"]["beam_pos"]
            snap.append({k: g[v][:] for k, v in (("x", "position/x"), ("y", "position/y"),
                         ("px", "momentum/x"), ("py", "momentum/y"), ("pz", "momentum/z"), ("w", "weight"))})
    with h5py.File(d / "Fields0.h5", "r") as f:
        fs = sorted(f["data"].keys(), key=int)
        bz = [f["data"][fs[1]]["Bz"][:], f["data"][fs[-1]]["Bz"][:]]
    a0, a1 = snap
    gam = np.sqrt(1.0 + a1["px"]**2 + a1["py"]**2 + a1["pz"]**2)
    sc = score(a1["x"], a1["y"], a1["px"], a1["py"], a1["w"])
    sc_lf = score(a1["x"] - 0.5 * DT * a1["px"] / gam, a1["y"] - 0.5 * DT * a1["py"] / gam,
                  a1["px"], a1["py"], a1["w"])
    fl = certified_marker_floor("maxwell_juttner_2d", len(a1["w"]), V_IV, eps=0.01, alpha=ALPHA_IV)
    utot, uelm = sc_t["Utot"], sc_t["Uelm"]
    np.save(d / "bz.npy", np.array(bz))
    return dict(tag=tag, ppc=ppc, seed=seed, merge=merge, wall_seconds=wall, n_init=2 * n // 2,
                n_end=int(len(a1["w"])), max_pz_end=float(np.max(np.abs(a1["pz"]))),
                w_max_over_mean=float(a1["w"].max() / a1["w"].mean()),
                ubal_norm_max=float(np.max(np.abs(sc_t["Ubal_norm"]))),
                energy_drift=float(np.max(np.abs(utot - utot[0])) / utot[0]),
                uelm_peak_frac=float(np.max(uelm) / utot[0]), uelm_gain=float(np.max(uelm) / uelm[0]),
                eq3_t0=score(a0["x"], a0["y"], a0["px"], a0["py"], a0["w"])["excess_lo"],
                eq3=sc, eq3_leapfrog_lo=sc_lf["excess_lo"], floor=fl)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=Path(__file__).with_name("smilei_2d_mj_results.json"))
    args = ap.parse_args()
    arms = [run_arm("ppc4", 4), run_arm("ppc32", 32)]
    for m in MERGE:
        arms.append(run_arm(m, 32, merge=m))
    for s in (1, 2):
        arms.append(run_arm(f"vranic_gen_s{s}", 32, seed=s, merge="vranic_gen"))
    gen = [a for a in arms if a["merge"] == "vranic_gen"]
    ppc_match = int(round(np.mean([a["n_end"] for a in gen]) / NXC**2))
    for s in (0, 1, 2):
        arms.append(run_arm(f"matched_ppc{ppc_match}_s{s}", ppc_match, seed=s))
    ref = run_arm("ppc128_ref", 128)
    arms.append(ref)
    bz_ref = np.load(RUNS / "smilei2d" / "ppc128_ref" / "bz.npy")
    for a in arms:
        bz = np.load(RUNS / "smilei2d" / a["tag"] / "bz.npy")
        a["bz12_err"], a["bz24_err"] = rel_l2(bz[0], bz_ref[0]), rel_l2(bz[1], bz_ref[1])
        a["uelm_peak_err"] = abs(a["uelm_peak_frac"] - ref["uelm_peak_frac"]) / ref["uelm_peak_frac"]
        a["floor_dynamic_gap"] = a["eq3"]["excess_lo"] - a["floor"]["support_floor_hi"]
    out = dict(setup=dict(code="Smilei v5.1 2Dcartesian (stock)", binary_sha256=sha256(SMILEI),
                          L=[LX, LY], nx=NXC, dt=DT, omega_p_T=NSTEPS * DT, u_boost=UB, gamma_b=GB,
                          alpha_mc2_over_kT=ALPHA, bins=[NXB, NXB, DPX, DPY], ppc_matched=ppc_match,
                          v_norm=[iv_lo_f64(V_IV), iv_hi_f64(V_IV)],
                          lean_capacity="PlasmaOccupancyExt.maxwell_juttner_2d_cap",
                          lean_floor="PlasmaOccupancyExt.maxwell_juttner_2d_marker_floor_sharp"),
               arms=arms)
    args.out.write_text(json.dumps(out, indent=1) + "\n")
    for a in arms:
        print(f"{a['tag']:18s} N={a['n_init']:6d}->{a['n_end']:6d} (Nmin={a['floor']['n_min_eps']}) "
              f"wmax={a['w_max_over_mean']:4.1f} Ubal={100*a['ubal_norm_max']:.3f}% "
              f"UBerr={100*a['uelm_peak_err']:4.1f}% Bz12={100*a['bz12_err']:5.2f}% Bz24={100*a['bz24_err']:5.2f}% "
              f"floor={100*a['floor']['support_floor_hi']:5.2f}% eq3={100*a['eq3']['excess_lo']:5.2f}% "
              f"lf={100*a['eq3_leapfrog_lo']:5.2f}% t0={100*a['eq3_t0']:4.2f}% wall={a['wall_seconds']:.1f}s")


if __name__ == "__main__":
    main()
