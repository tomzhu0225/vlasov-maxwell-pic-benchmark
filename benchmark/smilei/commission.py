"""Smilei namelist for two analytic checks. Set COMMISSION=wave or particles."""
import os
import numpy as np

mode = os.environ["COMMISSION"]
h, dt, length = 2., .5, 32.
Main(geometry="3Dcartesian", interpolation_order=2, cell_length=[h]*3,
     grid_length=[length]*3, number_of_patches=[2]*3, timestep=dt,
     simulation_time=4., EM_boundary_conditions=[["periodic"]],
     solve_poisson=False, solve_relativistic_poisson=False, print_every=4)

if mode == "wave":
    k = 2*np.pi/length
    omega = 2*np.arcsin(dt/h*np.sin(k*h/2))/dt

    def electric(x, y, z):
        return np.cos(k*x)

    def magnetic_half(x, y, z):
        return np.cos(k*x - omega*dt/2)

    def magnetic_center(x, y, z):
        return np.cos(k*x)

    ExternalField(field="Ey", profile=electric)
    ExternalField(field="Bz", profile=magnetic_half)
    ExternalField(field="Bz_m", profile=magnetic_center)
    DiagFields(every=1, fields=["Ey", "Bz", "Bz_m"])
    DiagProbe(every=1, origin=[9., 13., 12.], fields=["Ey", "Bz"])
elif mode == "particles":
    pos = np.array([[8.5, 18.2], [9.6, 19.1], [10.2, 20.7], [2., 3.]])
    mom = np.array([[0.25, -0.72], [0.15, 0.30], [-0.22, 0.40]])
    for name, sign in [("positive", 1.), ("negative", -1.)]:
        Species(name=name, position_initialization=pos.copy(), momentum_initialization=mom.copy(),
                mass=1., charge=sign, pusher="boris", boundary_conditions=[["periodic"]]*3)
    DiagFields(every=1, fields=["Rho", "Rho_positive", "Rho_negative", "Ex"])
else:
    raise ValueError("COMMISSION must be wave or particles")
DiagScalar(every=1, precision=16)
