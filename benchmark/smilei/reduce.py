"""Read Smilei's raw native diagnostics and export physically timed SI observations."""
import argparse
import csv
import json
from pathlib import Path
import h5py
import numpy as np
from physical import BUNIT, C, JUNIT, NUNIT, PROBES
from verify_commission import scalars

def dual_axes(name):
    axis="xyz".index(name[1])
    return tuple((i==axis) if name[0]=="E" else (i!=axis) for i in range(3))

def integral_square(field,dual):
    # The file's first dual node is outside the cube. Its remaining N nodes are midpoints.
    section=tuple(slice(1,None) if d else slice(None) for d in dual)
    v=field[section]**2
    w=[]
    for length,d in zip(v.shape,dual):
        a=np.ones(length)
        if not d:a[[0,-1]]=.5
        w.append(a)
    return float(np.einsum("i,j,k,ijk->",*w,v,optimize=True))

def trilinear(field,point,h,dual):
    index=(point+80.)/h+.5*np.asarray(dual)
    lower=np.floor(index).astype(int)
    w=index-lower
    total=0.
    for step in np.ndindex(2,2,2):
        total+=np.prod(np.where(step,w,1.-w))*field[tuple(lower+step)]
    return float(total)

def divergence_checks(d,L,h,config):
    with h5py.File(d/"Fields0.h5") as f0,h5py.File(d/"Fields1.h5") as f1:
        s0=f0["data/0000000000"];s1=f1["data/0000000000"]
        common=(slice(1,-1),)*3
        terms=[]
        for i,name in enumerate(["Ex","Ey","Ez"]):
            plus=list(common);plus[i]=slice(2,None)
            terms.append((s0[name][tuple(plus)]-s0[name][common])/h)
        div_e=sum(terms)
        rho=s1["Rho"][common]
        # Every dual volume centre in the fixed cube.
        bc=(slice(1,None),)*3
        dt=[]
        magnetic2=0.
        for i,name in enumerate(["Bx_m","By_m","Bz_m"]):
            minus=list(bc);minus[i]=slice(None,-1)
            v=s0[name][bc]
            dt.append((v-s0[name][tuple(minus)])/h)
            magnetic2+=np.sum(v*v)
        div_b=sum(dt)
        info=dict(h_mm=h,
            number_from_projected_charge=float(np.sum(rho)*h**3*NUNIT),
            magnetic_h_div_L2_over_B_L2=float(h*np.linalg.norm(div_b)/np.sqrt(magnetic2)))
        if np.any(rho):
            info.update(electric_div_minus_native_rho_relative_L2=float(np.linalg.norm(div_e-rho)/np.linalg.norm(rho)),
                        electric_div_minus_native_rho_relative_Linf=float(np.max(abs(div_e-rho))/np.max(abs(rho))))
        return info

def reduce_run(d):
    cfg=json.loads((d/"input.json").read_text())
    h,dt,L=(cfg[k] for k in ("h","dt","L"))
    s=scalars(d/"scalars.txt")
    if not np.allclose(s["time"],np.arange(len(s["time"]))*dt,atol=1e-14,rtol=0):
        raise ValueError("unexpected scalar clock")
    names=["Ex","Ey","Ez","Bx_m","By_m","Bz_m"]
    rows=[]
    with h5py.File(d/"Fields0.h5") as fields,h5py.File(d/"Probes0.h5") as fp,h5py.File(d/"Probes1.h5") as fn:
        nbox=round(160./h)
        for j in range(49):
            idx=round(j/dt)
            key=f"{idx:010d}"
            group=fields["data"][key]
            row={"light_mm":j}
            energy=0.
            for name in names:
                field=group[name][:]
                if field.shape!=(nbox+1,)*3: raise ValueError("invalid observed cube")
                x=.5*JUNIT*h**3*integral_square(field,dual_axes(name))
                row["field_"+name+"_J"]=x
                energy+=x
                if name=="Ex" and cfg.get("pair",False):
                    for target,label,native in zip(PROBES,["positive","reflected"],[fp,fn]):
                        row["Ex_"+label+"_V_m"]=C*BUNIT*trilinear(field,target,h,dual_axes(name))
                        row["native_Ex_"+label+"_V_m"]=C*BUNIT*float(native[key][1,0])
                if name=="Bz_m":
                    for target,label,native in zip(PROBES,["positive","reflected"],[fp,fn]):
                        row["Bz_"+label+"_T"]=BUNIT*trilinear(field,target,h,dual_axes(name))
                        row["native_Bz_"+label+"_T"]=BUNIT*float(native[key][0,0])
            km=s["Ukin"][idx]*JUNIT
            kp=s["Ukin"][idx+1]*JUNIT
            row.update(field_J=energy,kinetic_minus_J=km,kinetic_plus_J=kp,
                       kinetic_centered_J=(km+kp)/2,H_J=energy+(km+kp)/2)
            rows.append(row)
    with (d/"trace.csv").open("w",newline="") as o:
        writer=csv.DictWriter(o,fieldnames=list(rows[0]),lineterminator="\n")
        writer.writeheader();writer.writerows(rows)
    checks=divergence_checks(d,L,h,cfg)
    if cfg.get("particles",True):
        species=cfg.get("species",["cold","hot"])
        checks.update(number_from_weights=float(sum(s["Dens_"+label][0] for label in species)*NUNIT),
                      marker_count=int(sum(s["Ntot_"+label][0] for label in species)),
                      loss_J=float(np.max(np.abs(s["Ukin_bnd"]))*JUNIT))
    (d/"diagnostic-checks.json").write_text(json.dumps(checks,indent=2)+"\n")
    return rows,checks

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("run",type=Path)
    a=p.parse_args();rows,checks=reduce_run(a.run)
    print(json.dumps(checks,indent=2))
