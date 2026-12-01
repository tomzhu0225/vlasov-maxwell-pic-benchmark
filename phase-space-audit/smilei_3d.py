"""Smilei deck for a compact, initially neutral, current-carrying pair cloud."""
import numpy as np

Main(geometry="3Dcartesian", interpolation_order=2, cell_length=[0.25]*3,
     grid_length=[8.]*3, number_of_patches=[2]*3, timestep=0.0625, simulation_time=2.,
     EM_boundary_conditions=[["periodic"]], solve_poisson=False, print_every=8)
Vectorization(mode="off")
with np.load("markers.npz") as markers:
    for label, charge in [("electron",-1.),("positron",1.)]:
        Species(name=label,mass=1.,charge=charge,pusher="boris",
                position_initialization=markers["positions"].copy(),
                momentum_initialization=(-charge*markers["momenta"]).copy(),
                boundary_conditions=[["periodic"]]*3)
DiagTrackParticles(species="electron", every=8, attributes=["x","y","z","px","py","pz","w"])
DiagScalar(every=8,precision=16,vars=["Ukin","Uelm","Uelm_Ex","Uelm_Ey","Uelm_Ez",
                                      "Uelm_Bx_m","Uelm_By_m","Uelm_Bz_m","Dens_electron"])
