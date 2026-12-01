"""Run one input on an unmodified Smilei executable; no reference outputs are read."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
import numpy as np
from inventory import requested
from physical import FieldTables, particles
from yee_initial import grid_name

def sha256(path):
    file=hashlib.sha256()
    with open(path,"rb") as stream:
        for block in iter(lambda: stream.read(1<<20),b""): file.update(block)
    return file.hexdigest()

def generate(work,smilei,config,name,threads,exploratory=False,capture_receipt=True):
    from datetime import datetime,timezone
    dest=work/"runs"/name
    dest.mkdir(parents=True,exist_ok=True)
    if (dest/"native-run.json").exists():
        raise FileExistsError(f"{dest} already contains a completed run")
    grid=work/"build/grids"/grid_name(config["L"],config["h"])
    if not (grid/"grid.json").is_file(): raise FileNotFoundError(grid/"grid.json")
    (dest/"input.json").write_text(json.dumps(config,indent=2)+"\n")
    tic=time.perf_counter()
    if config.get("particles",True):
        generator=particles
        if config.get("pair",False):
            from pair_plasma import pair_markers
            generator=pair_markers
        arrays=generator(config,FieldTables(work/"build/tables"))
        np.savez(dest/"particles.npz",**arrays)
    init=time.perf_counter()-tic
    env=dict(os.environ,PLASMA_GRID=str(grid),PLASMA_RUN=str(dest),
             OMP_NUM_THREADS=str(threads),OPENBLAS_NUM_THREADS="1",PYTHONNOUSERSITE="1")
    if os.environ.get("SMILEI_PYTHONPATH"):
        env["PYTHONPATH"]=os.environ["SMILEI_PYTHONPATH"]
    env["SMILEI_BENCHMARK_SRC"]=str(Path(__file__).resolve().parent)
    deck=Path(__file__).with_name("mechanism_deck.py" if exploratory else "plasma.py").resolve()
    if config.get("confirmation",False):
        deck=Path(__file__).with_name("confirmation_deck.py").resolve()
    if config.get("pair",False):
        deck=Path(__file__).with_name("pair_deck.py").resolve()
    tic=time.perf_counter()
    with (dest/"run.log").open("w") as log:
        q=subprocess.run([str(smilei),str(deck)],cwd=dest,env=env,stdout=log,stderr=subprocess.STDOUT)
    elapsed=time.perf_counter()-tic
    if q.returncode or "\n END\n" not in (dest/"run.log").read_text(errors="replace"):
        raise RuntimeError(f"Smilei failed ({q.returncode}); inspect {dest/'run.log'}")
    if not capture_receipt:
        return dict(particle_setup_s=init,native_wall_s=elapsed)
    record=dict(name=name,finished_utc=datetime.now(timezone.utc).isoformat(),
                particle_setup_s=init,native_wall_s=elapsed,omp_threads=threads,
                deck_sha256=sha256(deck),binary_sha256=sha256(smilei),
                files={f.name:dict(bytes=f.stat().st_size,sha256=sha256(f)) for f in sorted(dest.iterdir())
                        if f.name.startswith("Fields") and f.suffix==".h5" or f.name in ["Probes0.h5","Probes1.h5","scalars.txt",
                                      "input.json","particles.npz","run.log"]})
    for filename in record["files"]:
        with (dest/filename).open("rb") as durable:
            os.fsync(durable.fileno())
    pending=dest/"native-run.pending"
    with pending.open("w") as durable:
        json.dump(record,durable,indent=2)
        durable.write("\n");durable.flush();os.fsync(durable.fileno())
    os.replace(pending,dest/"native-run.json")
    directory=os.open(dest,os.O_RDONLY|os.O_DIRECTORY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)
    print(name,elapsed,flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work",type=Path)
    ap.add_argument("smilei",type=Path)
    ap.add_argument("case")
    ap.add_argument("--threads",type=int,default=4)
    ap.add_argument("--exploratory",action="store_true")
    ap.add_argument("--pair",action="store_true")
    ap.add_argument("--confirmation",action="store_true")
    args=ap.parse_args()
    cases=requested(Path(__file__).resolve().parents[1]/"protocol.json")
    if args.exploratory:
        from explanatory import experiments
        cases=experiments(Path(__file__).resolve().parents[1]/"protocol.json")
    if args.pair:
        from pair_plasma import pair_cases
        cases=pair_cases()
    if args.confirmation:
        from confirmation import confirmation_cases
        cases=confirmation_cases()
    generate(args.work.resolve(),args.smilei.resolve(),cases[args.case],args.case,args.threads,args.exploratory)
