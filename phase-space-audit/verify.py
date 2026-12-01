"""Replay the reported readout decisions and check their bindings to the released inputs."""
import csv
from collections import defaultdict
from fractions import Fraction as F
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DATA = HERE/"measurements"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_csv(name):
    with (DATA/name).open() as stream:
        return list(csv.DictReader(stream))


def peaks(rows, keys):
    grouped=defaultdict(float)
    for r in rows:
        k=tuple(r[i] for i in keys)
        grouped[k]=max(grouped[k],float(r.get("excess",r.get("excess_hi"))))
    return grouped


def check_native_binding(receipt,config,deck,driver):
    record=json.loads((DATA/receipt).read_text())
    for key,filename in [("protocol_sha256",config),("deck_sha256",deck),("loading_script_sha256",driver)]:
        if record[key]!=digest(HERE/filename):
            raise ValueError(f"{receipt}: {filename} differs from its run binding")
    return record


def main():
    one=check_native_binding("native.json","protocol.json","smilei_deck.py","native.py")
    three=check_native_binding("clouds.json","protocol3d.json","smilei_3d.py","native3d.py")
    if one["binary_sha256"]!=three["binary_sha256"]:
        raise ValueError("Different Smilei executables")
    proof=json.loads((DATA/"lean.json").read_text())
    if proof["source_sha256"]!=digest(HERE/"PhaseOccupancy.lean"):
        raise ValueError("Lean source differs from its checked receipt")
    for name in ["analyze.py","cloud_bounds.py"]:
        subprocess.run([sys.executable,"-B",str(HERE/name)],check=True,env=os.environ|{"OPENBLAS_NUM_THREADS":"1"})
    rows=read_csv("snapshots.csv")
    native=[r for r in rows if r["solver"]=="Smilei"]
    grid=[r for r in rows if r["solver"]!="Smilei"]
    if (len(one["runs"]),len(three["runs"]),len(native),len(grid))!=(16,8,416,156):
        raise ValueError("Incomplete measurement cohorts")
    for nx,first in [("32",128),("64",512)]:
        budgets=peaks([r for r in native if r["nx"]==nx],["ppc","family","seed"])
        for (ppc,_,_),err in budgets.items():
            if (err<=.005)!=(int(ppc)>=first):raise ValueError("Longitudinal decision mismatch")
    early=[r for r in native if r["nx"]=="32" and r["ppc"]=="32" and r["t"]=="0"]
    assert len(early)==4 and all(r["flagged"]=="0" for r in early)
    assert max(float(r["mass_error"]) for r in grid)<2e-15
    assert max(float(r["edge_density"]) for r in grid)<8e-17
    assert all(r["flagged"]=="0" for r in grid if r["solver"]=="mc")
    for fam,nx,t,k in [("single","64","9",606),("double","128","4",2654)]:
        sel=[r for r in grid if (r["solver"],r["family"],r["nx"])==("superbee",fam,nx)]
        r=next(x for x in sel if x["t"]==t)
        assert int(r["k"])==k and r["flagged"]=="1"
        assert all(float(x["min_density"])>=0 and float(x["max_density"])<=35/16 for x in sel)
        max_drift=max(abs(float(x["energy"])/float(sel[0]["energy"])-1) for x in sel)
        assert max_drift < (.0021 if fam=="single" else .00055)
    cloud=read_csv("clouds.csv")
    sync=read_csv("collocated.csv")
    tags=("seed","particles","h","step","flagged")
    if {tuple(r[k] for k in tags) for r in cloud}!={tuple(r[k] for k in tags) for r in sync}:
        raise ValueError("Time-collocated decisions differ")
    from cloud_bounds import marker_floor
    for h,expected in [(2,208),(4,13296),(6,151441)]:
        assert marker_floor(h,F(1,200))==expected
        cases=peaks([r for r in cloud if int(r["h"])==h],["particles","seed"])
        for (particles,seed),err in cases.items():
            pass_expected=h==2 or (h==4 and int(particles)>=131072)
            if (err<=.005)!=pass_expected:raise ValueError((h,particles,seed))
    from score_histogram import score
    with (HERE/"example-readout.csv").open() as stream:
        sample=list(csv.DictReader(stream))
        ref=json.loads((HERE/"example-reference.json").read_text())
        example=score(ref,sample)
    assert F(example["excess_lower"])==F(2163,250000) and example["ids"]==["selected"]
    uncertain=score(ref|{"initial_positive_error":"0.003"},sample)
    assert F(uncertain["excess_lower"])==F(1413,250000)>F(1,200)
    # Independent exhaustive union check for unequal bin volumes and a nonzero initial tail.
    from itertools import combinations
    initial=[(F(1,3),F(2)),(F(2,3),F(1,2))]
    cells=[(F(1,10),F(2,5)),(F(1,4),F(2,5)),(F(1),F(1,5))]
    spec=dict(total_mass="1",tail_mass_upper="1/20",density_caps=[
        dict(volume=str(v),density_upper=str(b)) for v,b in initial])
    best=F(0)
    for n in range(len(cells)+1):
        for group in combinations(cells,n):
            v=sum((v for v,_ in group),F(0)); m=sum((m for _,m in group),F(0))
            # Fill the densest available initial cells first, then add the tail allowance.
            remaining=v; available=F(1,20)
            for width,height in initial:
                used=min(width,remaining); available+=used*height; remaining-=used
            best=max(best,m-min(F(1),available))
    general=score(spec,[dict(id=str(i),volume=str(v),mass_lower=str(m)) for i,(v,m) in enumerate(cells)])
    assert F(general["excess_lower"])==best and best>0
    print("Reproduced the Eulerian witnesses, all 24 Smilei cases, marker floors and readout decisions.")
    print("The stored Lean receipt matches the source. Run check_proof.py to check it in the kernel.")


if __name__=="__main__":
    main()
