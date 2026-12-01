"""Replay readouts from fresh or retained raw Smilei files, including staggering control."""
import argparse
import csv
from fractions import Fraction as F
import json
from pathlib import Path

import h5py
import numpy as np

from cloud_bounds import assess
from native import digest, HERE


def six_dimensional(folder,cfg,seed,count,stored):
    axes = cfg["position_semiaxes"]+cfg["momentum_semiaxes"]
    center = [4.0]*3+cfg["electron_drift"]
    result=[]
    with h5py.File(folder/"TrackParticlesDisordered_electron.h5") as f:
        for step in cfg["snapshot_steps"]:
            group=f[f"data/{step:010d}/particles/electron"]
            coords=np.stack([group[f"{comp}/{dim}"][:] for comp in ("position","momentum") for dim in "xyz"],axis=1)
            p=coords[:,3:]
            mid=coords.copy()
            if step:
                mid[:,:3]-=cfg["step"]/2*p/np.sqrt(1+(p*p).sum(axis=1))[:,None]
            for h in cfg["diagnostic_subdivisions"]:
                for name,points in (("as recorded",coords),("synchronized",mid)):
                    scaled=(points-np.array(center))/np.array(axes)*h
                    bins=np.floor(scaled).astype(np.int64)
                    # For coordinates close to a boundary, take the exact floor
                    # of the stored binary64 coordinate relative to the dyadic input values.
                    near=np.abs(scaled-np.rint(scaled)) < 1e-10
                    for i,j in np.argwhere(near):
                        bins[i,j]=((F(float(points[i,j]))-F(center[j]))*h)//F(axes[j])
                    bins-=bins.min(axis=0)
                    flat=np.ravel_multi_index(bins.T,bins.max(axis=0)+1)
                    _,hits=np.unique(flat,return_counts=True)
                    levels,mult=np.unique(hits,return_counts=True)
                    hist=[levels.tolist(),mult.tolist()]
                    if name=="as recorded":
                        if hist!=stored[f"s{step}_h{h}"]:raise ValueError("Native 3D ranks differ")
                    else:
                        result.append(dict(seed=seed,particles=count,h=h,step=step,**assess(hist,count,h)))
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--longitudinal",type=Path,required=True)
    ap.add_argument("--clouds",type=Path,required=True)
    ap.add_argument("--original-hashes",action="store_true",help="Check the archived native files byte for byte")
    ap.add_argument("--write",type=Path)
    args=ap.parse_args()
    meas=HERE/"measurements"
    with np.load(meas/"smilei.npz") as data:
        for label,trial in json.loads((meas/"native.json").read_text())["runs"].items():
            directory=args.longitudinal/label
            if args.original_hashes:
                for fn,sha in trial["files"].items():
                    if digest(directory/fn)!=sha:raise ValueError(fn)
            with h5py.File(directory/"ParticleBinning0.h5") as f:
                for t,counts in enumerate(data[label+"_counts"]):
                    if not np.array_equal(f[f"timestep{16*t:08d}"][:]*trial["particles"]/8,counts):
                        raise ValueError("Native longitudinal histogram differs")
    cfg=json.loads((HERE/"protocol3d.json").read_text())
    rows=[]
    for label,trial in json.loads((meas/"clouds.json").read_text())["runs"].items():
        directory=args.clouds/label
        if args.original_hashes:
            for fn,sha in trial["files"].items():
                if digest(directory/fn)!=sha:raise ValueError(fn)
        seed,count=map(int,label.split("_"))
        rows.extend(six_dimensional(directory,cfg,seed,count,trial["counts"]))
    if args.write:
        with args.write.open("x",newline="") as stream:
            writer=csv.DictWriter(stream,fieldnames=list(rows[0]),lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    else:
        with (meas/"collocated.csv").open() as stream:
            for a,b in zip(rows,csv.DictReader(stream),strict=True):
                if {k:str(v) for k,v in a.items()} != b:raise ValueError("Collocated readout differs")
    print(f"Independently checked the 16 longitudinal and 8 three-dimensional native records; {len(rows)} synchronized scores")


if __name__=="__main__":main()
