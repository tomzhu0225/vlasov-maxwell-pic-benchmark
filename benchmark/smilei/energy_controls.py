"""Measure the Yee magnetic centering correction and an independent six-face flux."""
import argparse
import csv
import json
from pathlib import Path
import h5py
import numpy as np
from scipy.integrate import simpson
from physical import JUNIT
from reduce import dual_axes, integral_square

def face_product(e,b,i,j,side,order):
    # Tangential E lives on the face. Tangential centered B lies halfway between faces.
    # Use only interior B on both faces so the rule also applies at a calculation boundary.
    w=([1.5,-.5] if order==2 else [35/16,-35/16,21/16,-5/16])
    n=e.shape[i]-1
    b_face=sum(a*np.take(b,1+k if side==0 else n-k,axis=i) for k,a in enumerate(w))
    v=np.take(e,0 if side==0 else n,axis=i)*b_face
    remaining=[a for a in range(3) if a!=i]
    for q,axis in enumerate(remaining):
        if axis==j:
            selection=[slice(None)]*2;selection[q]=slice(1,None)
            v=v[tuple(selection)]
        else:
            for edge in (0,-1):
                selection=[slice(None)]*2;selection[q]=edge
                v[tuple(selection)]*=.5
    return v.sum()

def assess(d):
    cfg=json.loads((d/"input.json").read_text())
    h,dt=cfg["h"],cfg["dt"]
    with (d/"trace.csv").open() as f:raw=list(csv.DictReader(f))
    trace=[]
    with h5py.File(d/"Fields0.h5") as f:
        for ct in range(49):
            g=f["data"][f"{round(ct/dt):010d}"]
            e=[g["E"+s][:] for s in "xyz"]
            b=[g["B"+s+"_m"][:] for s in "xyz"]
            correction=0.
            flux={2:0.,4:0.}
            for i in range(3):
                j,k=(i+1)%3,(i+2)%3
                curl=((e[k]-np.roll(e[k],1,axis=j))-(e[j]-np.roll(e[j],1,axis=k)))/h
                correction+=JUNIT*h**3*dt**2/8*integral_square(curl,dual_axes("B"+"xyz"[i]))
                for side,sgn in [(0,-1),(1,1)]:
                    for order in [2,4]:
                        flux[order]+=sgn*JUNIT*h*h*(face_product(e[j],b[k],i,j,side,order)-
                                                    face_product(e[k],b[j],i,k,side,order))
            trace.append(dict(light_mm=ct,magnetic_center_minus_cross_J=correction,
                         yee_cross_total_J=float(raw[ct]["H_J"])-correction,
                         face_flux_2_J_per_mm=flux[2],face_flux_4_J_per_mm=flux[4]))
    with (d/"energy-controls.csv").open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=trace[0],lineterminator="\n");w.writeheader();w.writerows(trace)
    result=dict(centered_decline_J=float(raw[0]["H_J"])-float(raw[-1]["H_J"]),
                cross_decline_J=trace[0]["yee_cross_total_J"]-trace[-1]["yee_cross_total_J"],
                initial_center_minus_cross_J=trace[0]["magnetic_center_minus_cross_J"],
                terminal_center_minus_cross_J=trace[-1]["magnetic_center_minus_cross_J"])
    for order in (2,4):
        q=[r[f"face_flux_{order}_J_per_mm"] for r in trace]
        result[f"outward_face_integral_{order}_J"]=float(simpson(q,dx=1.))
    (d/"energy-controls.json").write_text(json.dumps(result,indent=2)+"\n")
    return result

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("run",type=Path)
    print(json.dumps(assess(p.parse_args().run),indent=2))
