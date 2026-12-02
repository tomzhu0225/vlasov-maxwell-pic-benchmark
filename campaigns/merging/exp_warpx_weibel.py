#!/usr/bin/env python3
"""WarpX 26.11 1D2V quasi-neutral relativistic EM Weibel (filamentation) + Eq. 3 audit.
Phase space (z, u_x, u_z) is exactly Liouville (u_y = 0, B = B_y e_y, E = (E_x, 0, E_z)).
Initial beam_pos law: uniform z in [0, L) x 2D Gaussian (u_x, u_z) -> maxwellian_2d_profile."""
from __future__ import annotations
import argparse, json, math, os
from pathlib import Path
import numpy as np
from mpmath import iv
from pic_common import RUNS, WARPX_1D, run_watchdog, rel_l2, bin_keys, sha256, summarize_energy
from outward_caps import iv_exact, iv_lo_f64, iv_hi_f64, score_binned_weights, certified_marker_floor

c, me, qe, eps0 = 299792458.0, 9.1093837015e-31, 1.602176634e-19, 8.8541878128e-12
DE = 10e-6; WP = c / DE; N0 = eps0 * me * WP**2 / qe**2; B0 = me * WP / qe
L = 4.0 * DE; NX = 64; DT = 0.5 * (L / NX) / c; NSTEPS = 960; DIAG = 320
UXM, UXTH, UZTH, BY_SEED = 1.5, 0.10, 0.05, 0.06
DUX, DUZ, NZB = 0.04, 0.02, 16
V_IV = (iv_exact(L / NZB) * iv_exact(DUX) * iv_exact(DUZ)) / (
    2 * iv.pi * iv_exact(L) * iv_exact(UXTH) * iv_exact(UZTH))

RESAMPLE = {
    "vct_above": ("velocity_coincidence_thinning", "4.5e6 3.0e9 2.25e6", 64, "64::64"),
    "vct_med": ("velocity_coincidence_thinning", "1.5e7 3.0e9 7.5e6", 32, "64::64"),
    "vct_agg": ("velocity_coincidence_thinning", "6.0e7 3.0e9 3.0e7", 16, "64::64"),
    "levthin": ("leveling_thinning", None, 32, "128::128"),
}


def species_block(name: str, ppc: int, sign: float, resample: str | None) -> str:
    s = f"""{name}.species_type = electron
{name}.injection_style = NUniformPerCell
{name}.num_particles_per_cell_each_dim = {ppc}
{name}.profile = constant
{name}.density = {0.5 * N0:.12e}
{name}.momentum_distribution_type = gaussian
{name}.ux_m = {sign * UXM}
{name}.uy_m = 0.0
{name}.uz_m = 0.0
{name}.ux_th = {UXTH}
{name}.uy_th = 0.0
{name}.uz_th = {UZTH}
"""
    if resample:
        alg, du, minppc, trig = RESAMPLE[resample]
        s += f"{name}.do_resampling = 1\n{name}.resampling_algorithm = {alg}\n"
        s += f"{name}.resampling_min_ppc = {minppc}\n{name}.resampling_trigger_intervals = {trig}\n"
        if du:
            s += f"{name}.resampling_algorithm_velocity_grid_type = cartesian\n"
            s += f"{name}.resampling_algorithm_delta_u = {du}\n"
        else:
            s += f"{name}.resampling_algorithm_leveling_thinning_level_weight = 2.0e15\n"
    return s


def inputs(ppc: int, seed: int, resample: str | None) -> str:
    head = f"""max_step = {NSTEPS}
warpx.verbose = 0
amr.n_cell = {NX}
amr.max_grid_size = {NX}
amr.max_level = 0
geometry.dims = 1
geometry.prob_lo = 0.0
geometry.prob_hi = {L:.12e}
boundary.field_lo = periodic
boundary.field_hi = periodic
boundary.particle_lo = periodic
boundary.particle_hi = periodic
algo.particle_shape = 2
warpx.const_dt = {DT:.12e}
warpx.random_seed = {seed}
particles.species_names = beam_pos beam_neg ions
"""
    tail = f"""ions.species_type = proton
ions.injection_style = NUniformPerCell
ions.num_particles_per_cell_each_dim = 8
ions.profile = constant
ions.density = {N0:.12e}
ions.momentum_distribution_type = at_rest
ions.do_not_push = 1
warpx.B_ext_grid_init_style = parse_B_ext_grid_function
warpx.Bx_external_grid_function(x,y,z) = 0.0
warpx.By_external_grid_function(x,y,z) = {BY_SEED * B0:.12e} * sin(2.0 * pi * z / {L:.12e})
warpx.Bz_external_grid_function(x,y,z) = 0.0
warpx.reduced_diags_names = EF EP NP
EF.type = FieldEnergy
EF.intervals = 8
EP.type = ParticleEnergy
EP.intervals = 8
NP.type = ParticleNumber
NP.intervals = 8
diagnostics.diags_names = diag1
diag1.intervals = {DIAG}
diag1.diag_type = Full
diag1.fields_to_plot = Ex Ey Ez Bx By Bz
diag1.beam_pos.variables = ux uy uz w
"""
    return head + species_block("beam_pos", ppc, +1.0, resample) + \
        species_block("beam_neg", ppc, -1.0, resample) + tail


def read_parts(d: Path):
    n = int((d / "beam_pos/Header").read_text().splitlines()[9].strip())
    raw = (d / "beam_pos/Level_0/DATA_00000").read_bytes()
    assert len(raw) == 48 * n, "unexpected AMReX particle layout"
    a = np.frombuffer(raw[8 * n:], dtype="<f8").reshape(n, 5)  # z, w, px, py, pz (SI)
    return a[:, 0], a[:, 1], a[:, 2] / (me * c), a[:, 3] / (me * c), a[:, 4] / (me * c)


def read_by(d: Path) -> np.ndarray:
    raw = (d / "Level_0/Cell_D_00000").read_bytes()
    return np.frombuffer(raw[raw.index(b"\n") + 1:], dtype="<f8").reshape(6, NX)[4].copy()


def score(z, w, ux, uz) -> dict:
    keys = bin_keys([z, ux, uz], [L / NZB, DUX, DUZ], [L, None, None])
    return score_binned_weights(w, keys, "maxwellian_2d", V_IV)


def run_arm(tag: str, ppc: int, seed: int = 4171, resample: str | None = None) -> dict:
    d = RUNS / "warpx" / tag
    d.mkdir(parents=True, exist_ok=True)
    (d / "inputs").write_text(inputs(ppc, seed, resample))
    env = os.environ | {"OMP_NUM_THREADS": "4"}
    wall, _, _ = run_watchdog([str(WARPX_1D), "inputs"], d, env)
    ef = np.loadtxt(d / "diags/reducedfiles/EF.txt", skiprows=1)
    ep = np.loadtxt(d / "diags/reducedfiles/EP.txt", skiprows=1)
    npr = np.loadtxt(d / "diags/reducedfiles/NP.txt", skiprows=1)
    etot = ef[:, 2] + ep[:, 2]
    snaps = {k: d / f"diags/diag1{k:06d}" for k in (0, DIAG, 2 * DIAG, 3 * DIAG)}
    z0, w0, ux0, uy0, uz0 = read_parts(snaps[0])
    z, w, ux, uy, uz = read_parts(snaps[3 * DIAG])
    g = np.sqrt(1.0 + ux**2 + uy**2 + uz**2)
    sc = score(z, w, ux, uz)
    sc_lf = score(z - 0.5 * DT * c * uz / g, w, ux, uz)  # leapfrog half-step collocation control
    fl = certified_marker_floor("maxwellian_2d", len(w), V_IV, eps=0.01)
    return dict(tag=tag, ppc=ppc, seed=seed, resample=resample, wall_seconds=wall,
                n_init=int(npr[0, 3]), n_end=int(len(w)), max_uy_end=float(np.max(np.abs(uy))),
                w_max_over_mean=float(w.max() / w.mean()),
                energy_drift=summarize_energy(ef[:, 1], etot),
                ub_peak_frac=float(np.max(ef[:, 4]) / etot[0]), ub_gain=float(np.max(ef[:, 4]) / ef[0, 4]),
                eq3_t0=score(z0, w0, ux0, uz0)["excess_lo"], eq3=sc, eq3_leapfrog_lo=sc_lf["excess_lo"],
                floor=fl, by=[read_by(snaps[k]).tolist() for k in (DIAG, 2 * DIAG)])


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=Path(__file__).with_name("warpx_weibel_results.json"))
    args = ap.parse_args()
    arms = [run_arm("ppc32", 32), run_arm("ppc128", 128), run_arm("ppc512", 512)]
    for name in RESAMPLE:
        arms.append(run_arm(name, 512, resample=name))
    for s in (4172, 4173):
        arms.append(run_arm(f"vct_above_s{s}", 512, seed=s, resample="vct_above"))
    above = [a for a in arms if a["resample"] == "vct_above"]
    ppc_match = int(round(np.mean([a["n_end"] for a in above]) / NX))
    for s in (4171, 4172, 4173):
        arms.append(run_arm(f"matched_ppc{ppc_match}_s{s}", ppc_match, seed=s))
    ref = run_arm("ppc2048_ref", 2048)
    arms.append(ref)
    for a in arms:
        a["by10_err"] = rel_l2(np.array(a["by"][0]), np.array(ref["by"][0]))
        a["by20_err"] = rel_l2(np.array(a["by"][1]), np.array(ref["by"][1]))
        a["ub_peak_err"] = abs(a["ub_peak_frac"] - ref["ub_peak_frac"]) / ref["ub_peak_frac"]
        a["floor_dynamic_gap"] = a["eq3"]["excess_lo"] - a["floor"]["support_floor_hi"]
        del a["by"]
    out = dict(setup=dict(code="WarpX 26.11 1D (stock)", binary_sha256=sha256(WARPX_1D),
                          n0_m3=N0, d_e_m=DE, L_over_de=L / DE, nx=NX, dt_wp=DT * WP,
                          omega_p_T=NSTEPS * DT * WP, ux_drift=UXM, ux_th=UXTH, uz_th=UZTH,
                          by_seed_over_B0=BY_SEED, bins=[NZB, DUX, DUZ],
                          v_norm=[iv_lo_f64(V_IV), iv_hi_f64(V_IV)], ppc_matched=ppc_match,
                          lean_capacity="PlasmaOccupancyExt.maxwellian_2d_profile",
                          lean_floor="PlasmaOccupancyExt.maxwellian_2d_marker_floor_sharp"),
               arms=arms)
    args.out.write_text(json.dumps(out, indent=1) + "\n")
    for a in arms:
        print(f"{a['tag']:22s} N={a['n_init']:6d}->{a['n_end']:6d} (Nmin={a['floor']['n_min_eps']}) "
              f"wmax={a['w_max_over_mean']:4.1f} edrift={100*a['energy_drift']:.3f}% "
              f"UBerr={100*a['ub_peak_err']:4.1f}% By10={100*a['by10_err']:5.2f}% "
              f"By20={100*a['by20_err']:5.2f}% floor={100*a['floor']['support_floor_hi']:5.2f}% "
              f"eq3={100*a['eq3']['excess_lo']:5.2f}% lf={100*a['eq3_leapfrog_lo']:5.2f}% "
              f"t0={100*a['eq3_t0']:4.2f}% wall={a['wall_seconds']:.1f}s")


if __name__ == "__main__":
    main()
