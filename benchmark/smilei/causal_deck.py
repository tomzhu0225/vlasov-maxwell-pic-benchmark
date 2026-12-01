"""Two equal charge clouds with identical or opposite momenta, starting from zero fields."""
import json
import os
from pathlib import Path
import numpy as np

folder=Path(os.environ["CAUSAL_RUN"])
params=json.loads((folder/"input.json").read_text())
h,dt,L=(params[q] for q in ["h","dt","L"])
Main(geometry="3Dcartesian",interpolation_order=2,grid_length=[2*L]*3,cell_length=[h]*3,
     number_of_patches=[4]*3,timestep=dt,simulation_time=112+dt,
     EM_boundary_conditions=[["silver-muller"]],solve_poisson=False,solve_relativistic_poisson=False,
     reference_angular_frequency_SI=299792458000.,random_seed=params["seed"],print_every=round(28/dt))
Vectorization(mode="off")
with np.load(folder/"particles.npz") as markers:
    for name,sign in [("positive",1.),("negative",-1.)]:
        momenta=markers["p"].copy()
        if sign<0 and params["branch"]=="opposed":momenta*=-1
        Species(name=name,charge=sign,mass=1.,position_initialization=markers["x"].copy(),
                momentum_initialization=momenta,pusher="boris",boundary_conditions=[["remove"]]*3)
for field,dual in [("Ey",[0,1,0]),("Bz_m",[1,1,0])]:
    for x in [0.,45.,65.,85.]:
        point=np.array([x,0.,0.])
        start=np.floor((point+L)/h+.5*np.array(dual)).astype(int)
        DiagFields(every=round(1/dt),fields=[field],subgrid=tuple(slice(int(q),int(q+2)) for q in start))
DiagScalar(every=1,precision=16,vars=["Ukin","Uelm","Ukin_bnd","Ntot_positive","Ntot_negative","Dens_positive","Dens_negative"])
