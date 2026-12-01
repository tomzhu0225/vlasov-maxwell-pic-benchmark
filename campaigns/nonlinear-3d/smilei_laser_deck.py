"""Smilei v5.1 3D deck for Part 2: strongly absorbing quasi-neutral TE_01 laser-plasma."""
import json
import os
from pathlib import Path
import numpy as np

run_dir = Path(os.environ["WAVE2_RUN"])
cfg = json.loads((run_dir / "input.json").read_text())
h = float(cfg["h"])
dt = float(cfg["dt"])
L = float(cfg["L"])
cT = float(cfg["cT"])
guard = int(cfg["guard"])
n_patches = int(cfg["patches"])
diag_every = int(round(float(cfg["diag_dt"]) / dt))

Main(
    geometry="3Dcartesian",
    interpolation_order=2,
    grid_length=[2.0 * L] * 3,
    cell_length=[h] * 3,
    number_of_patches=[n_patches] * 3,
    timestep=dt,
    simulation_time=cT + 1.5 * dt,  # guarantees >= round(cT/dt)+1 steps despite float truncation
    EM_boundary_conditions=[[str(cfg.get("em_bc", "silver-muller"))]],
    solve_poisson=False,
    solve_relativistic_poisson=False,
    random_seed=int(cfg["seed"]),
    print_every=max(1, round(8.0 / dt)),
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
        return np.asarray(arr[idx])
    return profile


for field_name in ["Bx", "By", "Bz", "Bx_m", "By_m", "Bz_m"]:
    ExternalField(field=field_name, profile=make_b_profile(field_name))

species_mode = cfg["species_mode"]
scalar_vars = [
    "Ukin", "Uelm", "Ubal", "Ubal_norm", "Utot", "Ukin_bnd",
    "Uelm_Ex", "Uelm_Ey", "Uelm_Ez", "Uelm_Bx_m", "Uelm_By_m", "Uelm_Bz_m",
]
if species_mode != "vacuum":
    parts = np.load(run_dir / "particles.npz")
    merge_bins = int(cfg.get("merge_bins", 0))
    merge_opts = {} if merge_bins == 0 else dict(
        merging_method="vranic_cartesian",
        merge_every=int(cfg.get("merge_every", 8)),
        merge_min_packet_size=4,
        merge_max_packet_size=32,
        merge_min_particles_per_cell=int(cfg.get("merge_min_ppc", 16)),
        merge_momentum_cell_size=[merge_bins] * 3,
        merge_accumulation_correction=False,
    )
    Species(
        name="electron",
        position_initialization=parts["x_e"],
        momentum_initialization=parts["p_e"],
        mass=1.0,
        charge=-1.0,
        pusher="boris",
        boundary_conditions=[["remove"]] * 3,
        **merge_opts,
    )
    ion_mass = 1836.15267 if species_mode == "ep" else 1.0
    ion_name = "proton" if species_mode == "ep" else "positron"
    Species(
        name=ion_name,
        position_initialization=parts["x_i"],
        momentum_initialization=parts["p_i"],
        mass=ion_mass,
        charge=1.0,
        pusher="boris",
        boundary_conditions=[["remove"]] * 3,
    )
    parts.close()
    scalar_vars += [
        "Ukin_electron", f"Ukin_{ion_name}", "Ntot_electron", f"Ntot_{ion_name}",
        "Dens_electron", f"Dens_{ion_name}",
    ]

lo = round((L - 24.0) / h)
hi = round((L + 24.0) / h)
sub = tuple(slice(lo, hi + 1) for _ in range(3))
DiagFields(every=diag_every, fields=["Ex", "Ey", "Ez", "Bx_m", "By_m", "Bz_m"], subgrid=sub)
DiagFields(every=100000, fields=["Rho", "Bx", "By", "Bz"], subgrid=sub)

if cfg.get("track_particles", False):
    DiagTrackParticles(
        species="electron",
        every=diag_every,
        attributes=["x", "y", "z", "px", "py", "pz", "w"],
    )

DiagScalar(every=1, precision=16, vars=scalar_vars)
