"""Native Smilei v5.1 namelist. The external fields are read only at initialization."""
import json
import os
import numpy as np
from pathlib import Path

run_dir=Path(os.environ["PLASMA_RUN"])
grid_dir=Path(os.environ["PLASMA_GRID"])
cfg=json.loads((run_dir/"input.json").read_text())
grid=json.loads((grid_dir/"grid.json").read_text())
h,dt,L=cfg["h"],cfg["dt"],cfg["L"]
guard=grid["guard"]
bunit=cfg["Bunit_T"]
count=grid["number_cells"]
if grid["spacing_mm"]!=h or grid["halfwidth_mm"]!=L: raise ValueError("mismatched grid")
periodic=cfg.get("periodic",False)
bc="periodic" if periodic else "silver-muller"
Main(geometry="3Dcartesian", interpolation_order=2, timestep=dt, simulation_time=48.+dt,
     cell_length=[h]*3, grid_length=[2.*L]*3, number_of_patches=[4]*3,
     EM_boundary_conditions=[[bc]], solve_poisson=False, solve_relativistic_poisson=False,
     reference_angular_frequency_SI=299792458000., print_every=max(1,round(12./dt)),
     random_seed=cfg["seed"])
Vectorization(mode="off")

def initial_field(name):
    i="xyz".index(name[1])
    electric=name.startswith("E")
    dual=[(a==i) if electric else (a!=i) for a in range(3)]
    values=np.load(grid_dir/(name[:2]+".npy"),mmap_mode="r")
    curl=None if electric or name.endswith("_m") else np.load(grid_dir/("curlE"+name[1]+".npy"),mmap_mode="r")
    theta=np.deg2rad(cfg.get("tilt",0.))
    n=cfg["number"]/2e11
    def profile(x,y,z):
        xx=[np.asarray(q,dtype=float) for q in (x,y,z)]
        loc=tuple(np.rint(q/h+.5*d).astype(np.intp)+guard for q,d in zip(xx,dual))
        self_field=values[loc]
        if curl is not None:
            self_field=self_field-.5*dt*curl[loc]
        if electric:
            return np.asarray(n*self_field/bunit)
        a,b,c=[(q-L)/20. for q in xx]
        pulse_axis=(-np.cos(theta)*b,np.cos(theta)*a-np.sin(theta)*c,np.sin(theta)*b)[i]
        pulse=cfg["tesla"]*pulse_axis*np.exp(-.5*(a*a+b*b+c*c))
        return np.asarray((n*self_field+pulse)/bunit)
    return profile

for name in ["Ex","Ey","Ez","Bx","By","Bz","Bx_m","By_m","Bz_m"]:
    ExternalField(field=name,profile=initial_field(name))

if cfg.get("particles",True):
    pp=np.load(run_dir/"particles.npz")
    for label in ["cold","hot"]:
        Species(name=label,position_initialization=pp["x_"+label],momentum_initialization=pp["p_"+label],
                mass=1.,charge=1.,pusher="boris",
                boundary_conditions=[["periodic" if periodic else "remove"]]*3)
    pp.close()

# The Fields writer places a dual value half a cell below its index coordinate.
lo=round((L-80.)/h)
hi=round((L+80.)/h)
sub=tuple(slice(lo,hi+1) for _ in range(3))
outputs=["Ex","Ey","Ez","Bx_m","By_m","Bz_m"]
every=round(1./dt)
DiagFields(every=every,fields=outputs,subgrid=sub)
DiagFields(every=100000,fields=["Rho","Bx","By","Bz"],subgrid=sub)
for sign in [1,-1]:
    DiagProbe(every=every,origin=[L+sign*q for q in [55.,40.,40.]],fields=["Bz"])
items=["Ukin","Uelm","Ukin_bnd","Ubal","Utot"]
if cfg.get("particles",True):
    for label in ["cold","hot"]:
        items.extend([name+"_"+label for name in ["Ntot","Dens","Zavg","Ukin"]])
DiagScalar(every=1,precision=16,vars=items)
