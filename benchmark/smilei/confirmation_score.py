"""Apply the fixed inverse to native and two-level observations on both confirmation sets."""
import argparse
import csv
from fractions import Fraction as Q
import json
from pathlib import Path
import sys
from compact_readout import read
from confirmation import confirmation_cases
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from score import REF,load_csv,score

def extrapolate(coarse,medium):
    extrapolated=[]
    for a,b in zip(coarse,medium,strict=True):
        r={"light_mm":a["light_mm"]}
        for key in ["H_J","Bz_positive_T","Bz_reflected_T"]:
            r[key]="" if a[key]=="" else format(float((4*Q(b[key])-Q(a[key]))/3),".17g")
        extrapolated.append(r)
    return extrapolated

def make_summary(work,allow_partial=False):
    cases=confirmation_cases()
    out=work/"analysis/confirmation"
    out.mkdir(parents=True,exist_ok=True)
    for name,cfg in cases.items():
        d=work/"runs"/name
        if not (d/"native-run.json").exists():
            if allow_partial:continue
            raise ValueError("missing native evidence "+name)
        try:
            json.loads((d/"native-run.json").read_text())
        except (ValueError,OSError):
            if allow_partial:continue
            raise
        if not (d/"trace.csv").exists():read(d)
        if not (d/"score.json").exists():
            result=score(load_csv(d/"trace.csv"),cfg["number"],cfg["tesla"],cfg["hot_fraction"],REF,True,True)
            (d/"score.json").write_text(json.dumps(result,indent=2)+"\n")
    result={}
    for case in sorted({v["case"] for v in cases.values()}):
        cfg=cases["confirm-"+case+"-coarse"]
        results={}
        native={}
        for name in ["coarse","medium","fine"]:
            folder=work/"runs"/("confirm-"+case+"-"+name)
            if (folder/"score.json").exists():
                results[name]=json.loads((folder/"score.json").read_text())
                native[name]=load_csv(folder/"trace.csv")
        if "coarse" in native and "medium" in native:
            extrapolated=extrapolate(native["coarse"],native["medium"])
            dest=out/("two-level-"+case+".csv")
            with dest.open("w",newline="") as stream:
                w=csv.DictWriter(stream,fieldnames=extrapolated[0],lineterminator="\n");w.writeheader();w.writerows(extrapolated)
            results["two_level"]=score(extrapolated,cfg["number"],cfg["tesla"],cfg["hot_fraction"],REF,True,True)
        result[case]=results
    compact={}
    for group in ["S","V"]:
        compact[group]={}
        for method in ["coarse","medium","fine","two_level"]:
            rr=[r[method] for k,r in result.items() if k.startswith(group) and method in r]
            if rr:
                compact[group][method]=dict(n=len(rr),eligible=sum(v["four_reading_eligible"] for v in rr),
                    covered=sum(v["inverse"] is not None and v["inverse"]["covered"] for v in rr),
                    empty=sum(v["inverse"] is None for v in rr),
                    full_magnetic_pass=sum(v["screens"]["magnetic_trajectory"] for v in rr),
                    initial_max_uJ=max(v["initial_max_error_uJ"] for v in rr),
                    decline_max_uJ=max(v["decline_max_error_uJ"] for v in rr),
                    decline_min_uJ=min(v["decline_max_error_uJ"] for v in rr))
    tag="partial" if allow_partial else "final"
    (out/(tag+".json")).write_text(json.dumps(dict(summary=compact,cases=result),indent=2)+"\n")
    return compact

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("work",type=Path)
    ap.add_argument("--partial",action="store_true")
    a=ap.parse_args();print(json.dumps(make_summary(a.work,a.partial),indent=2))
