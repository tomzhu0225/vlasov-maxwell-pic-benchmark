"""Tabulate the isolated self field on the native Yee staggering, independently of PIC."""
import argparse
import json
from pathlib import Path
import time
import numpy as np
from physical import BETA, FieldTables

GUARD=6
CART="xyz"

def grid_name(L,h):
    return f"L{L:g}-h{h:g}"

def make_grid(tables,output,L,h):
    output.mkdir(parents=True,exist_ok=True)
    n=round(2*L/h)
    if not np.isclose(n*h,2*L): raise ValueError("nonintegral grid")
    index=np.arange(-GUARD,n+GUARD+1)
    tic=time.perf_counter()
    for kind in ["E","B"]:
        for i,axis in enumerate(CART):
            dual=[(a==i) if kind=="E" else (a!=i) for a in range(3)]
            coords=[h*(index-.5*d)-L for d in dual]
            field=np.lib.format.open_memmap(output/(kind+axis+".npy"),mode="w+",dtype="f8",
                                           shape=(len(index),)*3)
            for lo in range(0,len(index),8):
                sl=slice(lo,lo+8)
                points=np.stack(np.meshgrid(coords[0][sl],coords[1],coords[2],indexing="ij"),axis=-1)
                if kind=="E":
                    field[sl]=tables.component(points,i)
                else:
                    j,k=(i+1)%3,(i+2)%3
                    field[sl]=(BETA[j]*tables.component(points,k)-BETA[k]*tables.component(points,j))
            field.flush()
    for i,axis in enumerate(CART):
        j,k=(i+1)%3,(i+2)%3
        ej=np.load(output/("E"+CART[j]+".npy"),mmap_mode="r")
        ek=np.load(output/("E"+CART[k]+".npy"),mmap_mode="r")
        curl=((ek-np.roll(ek,1,axis=j))-(ej-np.roll(ej,1,axis=k)))/h
        np.save(output/("curlE"+axis+".npy"),curl)
    meta=dict(halfwidth_mm=L,spacing_mm=h,guard=GUARD,number_cells=n,seconds=time.perf_counter()-tic,
              stored_units="tesla for E/c and B, tesla/mm for curl(E/c); nominal particle number 2e11")
    (output/"grid.json").write_text(json.dumps(meta,indent=2)+"\n")
    print(meta,flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for n in ["tables","grids"]: parser.add_argument(n,type=Path)
    parser.add_argument("--halfwidth",type=float,required=True)
    parser.add_argument("--spacing",type=float,required=True)
    a=parser.parse_args()
    make_grid(FieldTables(a.tables),a.grids/grid_name(a.halfwidth,a.spacing),a.halfwidth,a.spacing)
