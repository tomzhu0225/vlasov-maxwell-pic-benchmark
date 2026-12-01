"""Independent spherical-mean numerical check and scoring for the prospective tilted pulses."""
import argparse
import csv
import json
from pathlib import Path
import sys
import numpy as np
from scipy.special import roots_legendre
from physical import PROBES,BETA,direct_electric
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from tilt_reference import history,ROOT

def spherical_mean(ct,point,angle):
    z,weights=roots_legendre(32)
    phi=2*np.pi*np.arange(64)/64
    rr=np.sqrt(1.-z[:,None]**2)
    u=np.stack(np.broadcast_arrays(rr*np.cos(phi),rr*np.sin(phi),z[:,None]),axis=-1)
    tau=ct/20.
    q=point/20.+tau*u
    y=q[:,:,1]
    density=(y+tau*(u[:,:,1]-y*(q*u).sum(axis=2)))*np.exp(-.5*(q*q).sum(axis=2))
    return .05*np.sin(np.deg2rad(angle))*np.sum(weights*np.mean(density,axis=1))/2

def test(work):
    out=work/"analysis"
    result={}
    for angle,tag in [(30,"plus30"),(-30,"minus30")]:
        truth=list(history(ROOT/"reference/data/physical",200000000000,".05",angle))
        with (out/f"tilt-reference-{tag}.csv").open("w",newline="") as stream:
            writer=csv.DictWriter(stream,fieldnames=truth[0],lineterminator="\n")
            writer.writeheader();writer.writerows(truth)
        check=[abs(spherical_mean(i,point,angle)-float(truth[i]["pulse_"+sign+"_T"]))
               for i in range(49) for sign,point in zip(["positive","reflected"],PROBES)]
        assert max(check)<1e-15
        ctrl=np.array([np.cross(BETA,direct_electric(PROBES-i*BETA,32))[:,2] for i in range(49)])
        cases={}
        for h in [5,4,2.5]:
            d=work/"runs"/f"tilt-{tag}-C07-L160-h{h:g}"
            with (d/"trace.csv").open() as f:obs=list(csv.DictReader(f))
            signals={}
            for ip,sign in enumerate(["positive","reflected"]):
                key="Bz_"+sign+"_T"
                v=np.array([float(row[key]) for row in obs])
                band=np.array([[float(row[key+"_low"]),float(row[key+"_high"])] for row in truth])
                ref=band.mean(axis=1);err=np.max(abs(v[:,None]-band),axis=1)
                independent=ctrl[:,ip]+np.array([spherical_mean(i,PROBES[ip],angle) for i in range(49)])
                assert np.all((band[:,0]<=independent)&(independent<=band[:,1]))
                uncertain=(band[:,0]*band[:,1]<=0)
                signals[sign]=dict(peak_normalized_error=float(err.max()/abs(ref).max()),
                    max_absolute_T=float(err.max()),worst_ct_mm=int(np.argmax(err)),
                    peak_abs_reference_T=float(abs(ref).max()),terminal_T=float(v[-1]),
                    ref_terminal_T=band[-1].tolist(),ambiguous_sign_samples=int(uncertain.sum()),
                    wrong_definite_sign=int(np.sum((~uncertain)&(v*ref<=0))),
                    reference_zero_crossing_bins=np.nonzero(ref[:-1]*ref[1:]<0)[0].tolist(),
                    observed_zero_crossing_bins=np.nonzero(v[:-1]*v[1:]<0)[0].tolist())
            cases[str(h)]=signals
            (d/"tilt-score.json").write_text(json.dumps(signals,indent=2)+"\n")
        result[tag]=dict(spherical_mean_error_T=max(check),cases=cases)
    (out/"tilt.json").write_text(json.dumps(result,indent=2)+"\n")
    return result

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("work",type=Path)
    print(json.dumps(test(p.parse_args().work),indent=2))
