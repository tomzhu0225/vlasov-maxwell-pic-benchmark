"""Run the 3D pair-cloud checks. Retain the multiplicity of every occupied-bin count."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import time

import numpy as np
from scipy.special import betaincinv, ndtri
from scipy.stats import qmc

from native import digest, HERE

CONFIG = HERE/"protocol3d.json"
DECK = HERE/"smilei_3d.py"


def loading(cfg, count, seed):
    u = qmc.Sobol(7,scramble=True,seed=seed).random_base2(count.bit_length()-1)
    directions = ndtri(u[:,:6])
    if not np.all(np.isfinite(directions)):
        raise ValueError("Non-finite Sobol normal direction")
    radius = np.sqrt(betaincinv(3,4,u[:,6]))
    ball = directions*(radius/np.linalg.norm(directions,axis=1))[:,None]
    x = 4+ball[:,:3]*np.array(cfg["position_semiaxes"])
    p = np.array(cfg["electron_drift"])+ball[:,3:]*np.array(cfg["momentum_semiaxes"])
    return np.ascontiguousarray(np.vstack([x.T,np.full(count,cfg["component_mass"]/count)])),np.ascontiguousarray(p.T)


def histograms(folder, cfg, count):
    import h5py
    origin = np.array([4]*3+cfg["electron_drift"])
    axes = np.array(cfg["position_semiaxes"]+cfg["momentum_semiaxes"])
    stored = {}
    with h5py.File(folder/"TrackParticlesDisordered_electron.h5") as tracking:
        for step in cfg["snapshot_steps"]:
            group = tracking[f"data/{step:010d}/particles/electron"]
            if not np.all(group["weight"][:] == cfg["component_mass"]/count):
                raise ValueError("Unexpected particle weights")
            coords = np.stack([group[f"{component}/{axis}"][:] for component in ("position","momentum")
                               for axis in "xyz"],axis=1)
            if coords.shape != (count,6) or not np.isfinite(coords).all():
                raise ValueError("Incomplete tracking record")
            for h in cfg["diagnostic_subdivisions"]:
                bins = np.floor((coords-origin)*(h/axes)).astype(np.int64)
                bins -= bins.min(axis=0)
                flat = np.ravel_multi_index(bins.T, bins.max(axis=0)+1)
                _, occupancies = np.unique(flat,return_counts=True)
                levels,multiplicities = np.unique(occupancies,return_counts=True)
                if levels@multiplicities != count:
                    raise ArithmeticError("Incomplete six-dimensional occupancy")
                stored[f"s{step}_h{h}"] = [levels.tolist(),multiplicities.tolist()]
    return stored


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--smilei",type=Path,required=True)
    ap.add_argument("--work",type=Path,required=True)
    ap.add_argument("--output",type=Path,required=True)
    args = ap.parse_args()
    cfg = json.loads(CONFIG.read_text())
    exe = args.smilei.resolve()
    if args.output.exists():
        raise FileExistsError(args.output)
    env = os.environ | {"OMP_NUM_THREADS":"2","OPENBLAS_NUM_THREADS":"1","PYTHONNOUSERSITE":"1"}
    if "SMILEI_PYTHONPATH" in env:
        env["PYTHONPATH"] = env["SMILEI_PYTHONPATH"]
    data = {"binary_sha256":digest(exe), "deck_sha256":digest(DECK),"protocol_sha256":digest(CONFIG),
            "loading_script_sha256":digest(Path(__file__)), "runs":{}}
    for seed in cfg["seeds"]:
        for count in cfg["particle_counts_per_species"]:
            label = f"{seed}_{count}"
            folder = args.work.resolve()/label
            folder.mkdir(parents=True,exist_ok=False)
            x,p = loading(cfg,count,seed)
            np.savez(folder/"markers.npz",positions=x,momenta=p)
            start=time.perf_counter()
            with (folder/"run.log").open("w") as stream:
                subprocess.run([str(exe),str(DECK)],cwd=folder,env=env,stdout=stream,stderr=subprocess.STDOUT,check=True)
            seconds=time.perf_counter()-start
            if "\n END\n" not in (folder/"run.log").read_text():
                raise RuntimeError(f"Incomplete native run: {folder}")
            counts = histograms(folder,cfg,count)
            scalar = np.loadtxt(folder/"scalars.txt")
            if not np.array_equal(scalar[:,0],np.array(cfg["snapshot_steps"])*cfg["step"]):
                raise ValueError("Scalar diagnostic cadence differs")
            data["runs"][label]={"counts":counts, "scalars":scalar.tolist(),"scalar_header":next(
                line.split()[1:] for line in reversed((folder/"scalars.txt").read_text().splitlines()) if line.startswith("#")),
                "seconds_observed":seconds, "files":{p:digest(folder/p) for p in
                    ["markers.npz","scalars.txt","TrackParticlesDisordered_electron.h5","run.log"]}}
            print(label,flush=True)
    args.output.write_text(json.dumps(data,separators=(",",":"))+"\n")


if __name__=="__main__":
    main()
