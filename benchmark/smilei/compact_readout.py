"""Stream the two native energy snapshots and the eight Yee nodes around each probe."""
import argparse
import csv
import json
from pathlib import Path
import h5py
import numpy as np
from physical import BUNIT,JUNIT,PROBES
from reduce import dual_axes,integral_square
from verify_commission import scalars

def read(d):
    cfg=json.loads((d/"input.json").read_text())
    h,L,dt=[cfg[x] for x in ("h","L","dt")]
    s=scalars(d/"scalars.txt")
    out=[dict(light_mm=t,H_J="",Bz_positive_T=0.,Bz_reflected_T=0.) for t in range(49)]
    with h5py.File(d/"Fields0.h5") as f:
        for ct in [0,48]:
            idx=round(ct/dt)
            g=f["data"][f"{idx:010d}"]
            field=.5*JUNIT*h**3*sum(integral_square(g[n][:],dual_axes(n)) for n in g)
            out[ct]["H_J"]=float(field+JUNIT*(s["Ukin"][idx]+s["Ukin"][idx+1])/2)
    for j,(point,label) in enumerate(zip(PROBES,["positive","reflected"])):
        q=(point+L)/h+np.array([.5,.5,0.]);w=q-np.floor(q)
        with h5py.File(d/f"Fields{j+1}.h5") as f:
            for ct in range(49):
                a=f["data"][f"{round(ct/dt):010d}"]["Bz_m"][:]
                if a.shape!=(2,2,2):raise ValueError("invalid compact probe tile")
                out[ct]["Bz_"+label+"_T"]=BUNIT*sum(np.prod(np.where(k,w,1-w))*a[k]
                                                      for k in np.ndindex(2,2,2))
    with (d/"trace.csv").open("w",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=out[0],lineterminator="\n")
        writer.writeheader();writer.writerows(out)
    return out

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("run",type=Path)
    print(read(p.parse_args().run)[-1])
