"""Smilei namelist for a globally neutral, counterstreaming electron-positron cloud."""
import json
import os
from pathlib import Path
import numpy as np

run=Path(os.environ["PLASMA_RUN"])
mesh=Path(os.environ["PLASMA_GRID"])
config=json.loads((run/"input.json").read_text())
grid=json.loads((mesh/"grid.json").read_text())
h,dt,L=(config[k] for k in ("h","dt","L"))
assert grid["spacing_mm"]==h and grid["halfwidth_mm"]==L
Main(geometry="3Dcartesian",interpolation_order=2,grid_length=[2*L]*3,cell_length=[h]*3,
     number_of_patches=[4]*3,timestep=dt,simulation_time=48.+dt,
     EM_boundary_conditions=[["silver-muller"]],solve_poisson=False,
     solve_relativistic_poisson=False,reference_angular_frequency_SI=299792458000.,
     random_seed=config["seed"],print_every=12)
Vectorization(mode="off")
def magnetic(name):
    axis="xyz".index(name[1])
    array=np.load(mesh/(name+".npy"),mmap_mode="r")
    def profile(x,y,z):
        idx=tuple(np.rint(q/h+(.5 if i!=axis else 0.)).astype(np.intp)+grid["guard"]
                  for i,q in enumerate([np.asarray(x),np.asarray(y),np.asarray(z)]))
        return np.asarray(array[idx]/config["Bunit_T"])
    return profile
# The two electric initial fields cancel. With E(0)=0, Faraday's first half-step adds zero.
for name in ["Bx","By","Bz"]:
    ExternalField(field=name,profile=magnetic(name))
parts=np.load(run/"particles.npz")
for label in config["species"]:
    Species(name=label,position_initialization=parts["x_"+label],momentum_initialization=parts["p_"+label],
            mass=1.,charge=1. if label.startswith("pos_") else -1.,pusher="boris",
            boundary_conditions=[["remove"]]*3)
parts.close()
lo=round((L-80)/h);hi=round((L+80)/h)
sub=tuple(slice(lo,hi+1) for _ in range(3))
DiagFields(every=1,fields=["Ex","Ey","Ez","Bx_m","By_m","Bz_m"],subgrid=sub)
DiagFields(every=100000,fields=["Rho","Bx","By","Bz"]+["Rho_"+s for s in config["species"]],subgrid=sub)
for sign in [1,-1]:
    DiagProbe(every=1,fields=["Bz","Ex"],origin=[L+sign*x for x in [55.,40.,40.]])
items=["Ukin","Uelm","Ukin_bnd","Ubal","Utot"]
for label in config["species"]:
    items.extend([kind+"_"+label for kind in ["Ntot","Dens","Zavg","Ukin"]])
DiagScalar(every=1,precision=16,vars=items)
