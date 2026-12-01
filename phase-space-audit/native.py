"""Run the prescribed Smilei jobs and retain their lossless diagnostic counts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

import numpy as np
from scipy.special import betaincinv
from scipy.stats import qmc

HERE = Path(__file__).resolve().parent
DECK = HERE / "smilei_deck.py"
PROTOCOL = HERE / "protocol.json"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def loading(family, count, seed):
    sample = qmc.Sobol(2, scramble=True, seed=seed).random_base2(count.bit_length() - 1)
    x = (np.argsort(np.argsort(sample[:, 0])) + 0.5) * (8 / count)
    quantile = sample[:, 1]
    drift = 0.6*np.sin(np.pi*x/4)
    if family == "single":
        p = drift + 0.5*(2*betaincinv(4, 4, quantile)-1)
    else:
        branch = (quantile >= 0.5).astype(int)
        p = drift + 2*branch-1 + 0.25*(2*betaincinv(4, 4, 2*quantile-branch)-1)
    return np.stack([x, np.full(count, 8 / count)]), np.stack([p, np.zeros_like(p), np.zeros_like(p)])


def extract(folder, count):
    import h5py
    counts, peak = [], []
    with h5py.File(folder/"ParticleBinning0.h5") as bins, h5py.File(folder/"Fields0.h5") as fields:
        for t in range(13):
            raw = bins[f"timestep{16*t:08d}"][:] * (count/8)
            if raw.shape != (64, 128) or not np.all(raw == raw.astype(np.uint32)) or raw.sum() != count:
                raise ValueError("Native phase histogram lost markers or changed its units")
            counts.append(raw.astype(np.uint32))
            peak.append(np.max(np.abs(fields[f"data/{16*t:010d}/Ex"][:])))
    scalar = np.loadtxt(folder/"scalars.txt")
    if not np.array_equal(scalar[:,0], np.arange(13)) or not np.allclose(scalar[:,3],8,rtol=1e-12,atol=0):
        raise ValueError("Native scalar time or normalization mismatch")
    return {"counts": np.stack(counts), "peak_field": np.array(peak), "energy": scalar[:,1]+scalar[:,2]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--smilei", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    cfg = json.loads(PROTOCOL.read_text())
    exe = args.smilei.resolve()
    args.output.mkdir(parents=True, exist_ok=False)
    env = os.environ | {"OMP_NUM_THREADS":"1", "OPENBLAS_NUM_THREADS":"1", "PYTHONNOUSERSITE":"1"}
    if "SMILEI_PYTHONPATH" in env:
        env["PYTHONPATH"] = env["SMILEI_PYTHONPATH"]
    receipt = {"binary_sha256":digest(exe), "deck_sha256":digest(DECK), "protocol_sha256":digest(PROTOCOL),
               "loading_script_sha256":digest(Path(__file__)), "runs":{}}
    arrays = {}
    for family in cfg["families"]:
        for seed in cfg["smilei"]["scramble_seeds"]:
            for ppc in cfg["smilei"]["particles_per_cell"]:
                label = f"{family}_{seed}_{ppc}"
                folder = args.work.resolve()/label
                folder.mkdir(parents=True, exist_ok=False)
                count = 64*ppc
                x, p = loading(family, count, seed)
                np.savez(folder/"markers.npz", positions=x, momenta=p)
                start = time.perf_counter()
                with (folder/"run.log").open("w") as stream:
                    subprocess.run([str(exe),str(DECK)], cwd=folder, env=env,
                                   stdout=stream, stderr=subprocess.STDOUT, check=True)
                wall = time.perf_counter()-start
                if "\n END\n" not in (folder/"run.log").read_text():
                    raise RuntimeError(f"Incomplete Smilei run in {folder}")
                for key, data in extract(folder,count).items():
                    arrays[f"{label}_{key}"] = data
                receipt["runs"][label] = {"particles":count, "seconds_observed":wall, "files":{
                    name:digest(folder/name) for name in ["markers.npz","ParticleBinning0.h5",
                                                         "Fields0.h5","scalars.txt","run.log"]}}
                print(label, flush=True)
    archive = args.output/"smilei.npz"
    np.savez_compressed(archive, **arrays)
    receipt["readout_sha256"] = digest(archive)
    (args.output/"native.json").write_text(json.dumps(receipt, indent=2)+"\n")


if __name__ == "__main__":
    main()
