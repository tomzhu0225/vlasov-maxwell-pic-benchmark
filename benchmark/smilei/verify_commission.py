"""Test independently known fields and charge against untouched Smilei HDF5 diagnostics."""
import argparse
import json
from pathlib import Path
import h5py
import numpy as np
from physical import BETA, PROBES, FieldTables, direct_electric

def scalars(path):
    lines=path.read_text().splitlines()
    columns=next(l.lstrip("#").split() for l in lines if l.startswith("#") and l.lstrip("# ").startswith("time "))
    data=np.loadtxt(path,ndmin=2)
    return dict(zip(columns,data.T))

def verify(runs,table):
    wave=runs/"commission-wave"
    dt,h,k=.5,2.,2*np.pi/32.
    omega=2*np.arcsin(dt/h*np.sin(k*h/2))/dt
    xmax={k:0. for k in ("Ey","Bz","Bz_m","native_probe_Ey","native_probe_Bz")}
    with h5py.File(wave/"Fields0.h5") as fields, h5py.File(wave/"Probes0.h5") as probes:
        for key,group in fields["data"].items():
            n=int(key)
            for name in ["Ey","Bz","Bz_m"]:
                x=h*(np.arange(group[name].shape[0])-(.5 if name!="Ey" else 0.))
                shift=.5 if name=="Bz" else 0.
                factor=np.cos(omega*dt/2) if name=="Bz_m" and n>0 else 1.
                expected=factor*np.cos(k*x-omega*(n+shift)*dt)
                xmax[name]=max(xmax[name],float(np.max(np.abs(group[name][:]-expected[:,None,None]))))
            phase=k*9.-omega*n*dt
            for i,(name,amp) in enumerate([("native_probe_Ey",np.cos(k*h/2)),
                   ("native_probe_Bz",(.75+.25*np.cos(k*h))*(np.cos(omega*dt/2) if n else 1.))]):
                xmax[name]=max(xmax[name],abs(float(probes[key][i,0])-amp*np.cos(phase)))
    part=runs/"commission-particles"
    s=scalars(part/"scalars.txt")
    expected=np.array([2.,3.])@(np.sqrt(1.+np.sum(np.array([[.25,.15,-.22],[-.72,.3,.4]])**2,axis=1))-1.)
    pmax={key:float(np.max(np.abs(s[key]-value))) for key,value in [
        ("Ukin_positive",expected),("Ukin_negative",expected),("Zavg_positive",1.),
        ("Zavg_negative",-1.),("Ukin",2*expected),("Dens_positive",5.),("Dens_negative",5.)]}
    with h5py.File(part/"Fields0.h5") as fields:
        for name,target in [("Rho_positive",5.),("Rho_negative",-5.)]:
            pmax["volume_"+name]=max(abs(h**3*group[name][:-1,:-1,:-1].sum()-target)
                                      for group in fields["data"].values())
        pmax["max_ex"]=max(np.max(np.abs(group["Ex"][:])) for group in fields["data"].values())
    t=FieldTables(table)
    points=np.vstack([PROBES,PROBES-48*BETA,[[37.,10.,-8.],[34.,25.,12.],[90.,45.,30.],
                         [160.,150.,-130.],[-178.,-172.,170.],[32.,0.,0.]]])
    ref=direct_electric(points,48)
    direct_error=np.max(np.abs(ref-direct_electric(points,64)))
    sample=t.values(points)
    relative=np.linalg.norm(sample-ref,axis=1)/np.linalg.norm(ref,axis=1)
    assert max(xmax.values())<2e-13, xmax
    assert max(pmax.values())<2e-13, pmax
    assert max(relative)<1e-4, relative
    return dict(wave_max_absolute=xmax, particle_max_absolute=pmax,
        field_test_points_mm=points.tolist(), field_vector_relative_errors=relative.tolist(),
        gauss_orders_48_64_max_component_tesla=float(direct_error),
        field_component_max_absolute_tesla=float(abs(sample-ref).max()),
        field_probe_axial_absolute_tesla=np.abs(np.cross(BETA,sample[:2]-ref[:2])[:,2]).tolist())

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ["runs","tables","out"]: p.add_argument(name,type=Path)
    a=p.parse_args()
    result=verify(a.runs,a.tables)
    a.out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))
