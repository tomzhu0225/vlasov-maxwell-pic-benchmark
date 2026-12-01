"""Smilei 5.1 namelist. Inputs use its normalized plasma units (c = 1)."""
import numpy as np

Main(geometry="1Dcartesian", interpolation_order=2, cell_length=[0.125],
     grid_length=[8.0], number_of_patches=[4], timestep=0.0625, simulation_time=12.,
     EM_boundary_conditions=[["periodic"]], solve_poisson=False, print_every=16)
Vectorization(mode="off")
with np.load("markers.npz") as markers:
    Species(name="electron", mass=1., charge=-1., pusher="boris",
            position_initialization=markers["positions"].copy(),
            momentum_initialization=markers["momenta"].copy(), boundary_conditions=[["periodic"]])
Species(name="ion", mass=1836., charge=1., position_initialization="regular",
        momentum_initialization="cold", number_density=1., particles_per_cell=8,
        time_frozen=100., boundary_conditions=[["periodic"]])
DiagParticleBinning(deposited_quantity="weight", species=["electron"], every=16,
                    axes=[["x",0.,8.,64],["px",-4.,4.,128]])
DiagScalar(every=16, precision=16, vars=["Ukin","Uelm","Dens_electron"])
DiagFields(every=16, fields=["Ex"])
