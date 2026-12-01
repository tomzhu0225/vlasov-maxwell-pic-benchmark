"""Smilei v5.1 3D deck for high-omega_p*T quasi-neutral counterstreaming pair plasma."""
import json
import os
from pathlib import Path
import numpy as np

run_dir = Path(os.environ["PILOT_RUN"])
cfg = json.loads((run_dir / "input.json").read_text())
h = float(cfg["h"])
dt = float(cfg["dt"])
L = float(cfg["L"])
cT = float(cfg["cT"])
guard = int(cfg["guard"])
bunit = float(cfg["Bunit_T"])
n_patches = int(cfg["patches"])
diag_every = int(round(float(cfg["diag_dt"]) / dt))

Main(
    geometry="3Dcartesian",
    interpolation_order=2,
    grid_length=[2.0 * L] * 3,
    cell_length=[h] * 3,
    number_of_patches=[n_patches] * 3,
    timestep=dt,
    simulation_time=cT + dt,
    EM_boundary_conditions=[["silver-muller"]],
    solve_poisson=False,
    solve_relativistic_poisson=False,
    reference_angular_frequency_SI=299792458000.0,
    random_seed=int(cfg["seed"]),
    print_every=max(1, round(12.0 / dt)),
)
Vectorization(mode="off")

def make_b_profile(name):
    axis = "xyz".index(name[1])
    arr = np.load(run_dir / f"{name[:2]}.npy", mmap_mode="r")
    def profile(x, y, z):
        idx = tuple(
            np.rint(np.asarray(q, dtype=float) / h + (0.5 if i != axis else 0.0)).astype(np.intp) + guard
            for i, q in enumerate((x, y, z))
        )
        return np.asarray(arr[idx] / bunit)
    return profile

for field_name in ["Bx", "By", "Bz", "Bx_m", "By_m", "Bz_m"]:
    ExternalField(field=field_name, profile=make_b_profile(field_name))

parts = np.load(run_dir / "particles.npz")
for label, q_sign in [("positron", 1.0), ("electron", -1.0)]:
    Species(
        name=label,
        position_initialization=parts[f"x_{label}"],
        momentum_initialization=parts[f"p_{label}"],
        mass=1.0,
        charge=q_sign,
        pusher="boris",
        boundary_conditions=[["remove"]] * 3,
    )
parts.close()

lo = round((L - 80.0) / h)
hi = round((L + 80.0) / h)
sub = tuple(slice(lo, hi + 1) for _ in range(3))
DiagFields(every=diag_every, fields=["Ex", "Ey", "Ez", "Bx_m", "By_m", "Bz_m"], subgrid=sub)
DiagFields(every=100000, fields=["Rho", "Bx", "By", "Bz"], subgrid=sub)

for pt in cfg["probes_mm"]:
    DiagProbe(every=diag_every, fields=["Ex", "Ey", "Ez", "Bx", "By", "Bz"], origin=[L + c for c in pt])

if cfg.get("track_particles", False):
    track_every = int(round(float(cfg["track_dt"]) / dt))
    DiagTrackParticles(
        species="positron",
        every=track_every,
        attributes=["x", "y", "z", "px", "py", "pz", "w"],
    )

DiagScalar(
    every=1,
    precision=16,
    vars=[
        "Ukin", "Uelm", "Ukin_bnd", "Ubal", "Utot",
        "Uelm_Ex", "Uelm_Ey", "Uelm_Ez", "Uelm_Bx_m", "Uelm_By_m", "Uelm_Bz_m",
        "Ukin_positron", "Ukin_electron", "Ntot_positron", "Ntot_electron",
        "Dens_positron", "Dens_electron",
    ],
)
