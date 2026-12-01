"""Score neutral-pair exterior signals against sealed enclosures and external direct quadrature."""
import argparse
import csv
import json
from pathlib import Path
import numpy as np
from physical import BETA,C,PROBES,direct_electric

def read(path):
    with path.open() as f:return list(csv.DictReader(f))

def validate(work):
    d=work/"analysis/pair-reference"
    rows=read(d/"pair-reference.csv")
    direct={s:[] for s in ["Ex","Bz"]}
    for t in range(49):
        left=direct_electric(PROBES-BETA*t,40)
        right=direct_electric(PROBES+BETA*t,40)
        direct["Ex"].append(C*(left-right)[:,0]/2)
        direct["Bz"].append(np.cross(BETA,(left+right)/2)[:,2])
    bands={}
    for s,unit in [("Ex","V_m"),("Bz","T")]:
        for k,label in enumerate(["positive","reflected"]):
            name=s+"_"+label+"_"+unit
            a=np.array([[float(r[name+"_low"]),float(r[name+"_high"])] for r in rows])
            truth=np.array(direct[s])[:,k]
            if np.any(truth<a[:,0]) or np.any(truth>a[:,1]):raise ValueError(name+" independent sample outside bounds")
            bands[name]=a
    result={}
    for root in sorted((work/"runs").glob("pair-*")):
        observed=read(root/"trace.csv");results={}
        for name,band in bands.items():
            v=np.array([float(r[name]) for r in observed])
            scale=np.max(abs(band.mean(axis=1)))
            error=np.max(abs(v[:,None]-band),axis=1)
            if name.startswith("Bz"):
                metric=float(np.max(abs(v[:,None]-band)/abs(band)))
            else:metric=float(max(error)/scale)
            results[name]=dict(max_absolute=float(max(error)),error_metric=metric,
                peak_scale=scale,terminal=float(v[-1]),terminal_reference=band[-1].tolist(),
                target_pass=bool(metric<=.03),worst_ct_mm=int(np.argmax(error)))
        for symbol,unit,sign in [("Bz","T",-1.),("Ex","V_m",1.)]:
            err=max(abs(float(r[symbol+"_positive_"+unit])-sign*float(r[symbol+"_reflected_"+unit])) for r in observed)
            results[symbol+"_symmetry_max_abs"]=err
        result[root.name]=results
        (root/"pair-score.json").write_text(json.dumps(results,indent=2)+"\n")
    (d/"pair-scores.json").write_text(json.dumps(result,indent=2)+"\n")
    return result

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("work",type=Path)
    print(json.dumps(validate(p.parse_args().work),indent=2))
