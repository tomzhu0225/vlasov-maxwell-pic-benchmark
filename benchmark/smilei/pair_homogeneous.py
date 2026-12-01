"""Evaluate the same homogeneous Maxwell solver on independent two-species data."""
import argparse
import json
from pathlib import Path
import time
import numpy as np
import sys
from physical import C,BETA,FieldTables,PROBES
from homogeneous import initial,kinetic_energy,verify
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from full_field import apply_arrays
import csv

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("tables",type=Path);p.add_argument("out",type=Path)
    p.add_argument("--h",type=float,default=4.);p.add_argument("--L",type=float,default=160.)
    p.add_argument("--save-input",action="store_true")
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True);tic=time.perf_counter()
    fields=initial(FieldTables(a.tables),a.L,a.h,1.,0.)
    fields[:3]=0.
    geom=dict(origin_mm=[-a.L]*3,spacing_mm=a.h,observation_halfwidth_mm=80.,
              source_radius_mm=28.,source_center_mm=[0.]*3,observation_center_mm=[0.]*3,
              probes_mm=PROBES.tolist(),light_mm=list(range(49)),initial_kinetic_J=kinetic_energy(2e11,.4))
    (a.out/"geometry.json").write_text(json.dumps(geom,indent=2)+"\n")
    if a.save_input:np.savez_compressed(a.out/"initial-fields.npz",E_V_m=fields[:3]*C,B_T=fields[3:])
    rows=apply_arrays(fields[:3]*C,fields[3:],geom)
    with (a.out/"trace.csv").open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=rows[0],lineterminator="\n");w.writeheader();w.writerows(rows)
    print("seconds",time.perf_counter()-tic,"terminal",rows[-1],flush=True)
