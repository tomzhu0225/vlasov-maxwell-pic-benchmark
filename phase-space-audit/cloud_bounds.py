"""Outward rational bounds for the six-dimensional concentration profile."""
import argparse
import csv
from fractions import Fraction as F
from functools import lru_cache
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def atan_bounds(q,n):
    terms = [F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(n+1)]
    partial = sum(terms[:-1])
    return sorted((partial,partial+terms[-1]))


# Machin's identity and the alternating-series remainder.
a0,a1 = atan_bounds(5,30)
b0,b1 = atan_bounds(239,10)
PI_LO,PI_HI = 16*a0-4*b1,16*a1-4*b0


def root_bracket(q):
    if q >= 1:
        return F(1),F(1)
    scale = 1 << 60
    upper = scale
    lower = 0
    while upper-lower > 1:
        mid = (lower+upper)//2
        if mid**3*q.denominator <= q.numerator*scale**3:
            lower = mid
        else:
            upper = mid
    return F(lower,scale),F(upper,scale)


def profile(s):
    return s**3*(20+s*(-45+s*(36-10*s)))


@lru_cache(maxsize=None)
def capacity(k,h):
    v = F(6*k,h**6)
    low = root_bracket(v/PI_HI**3)[0]
    high = root_bracket(v/PI_LO**3)[1]
    return profile(low),profile(high)

def marker_floor(h,tolerance):
    """Smallest count for which the support-only obstruction fits the tolerance."""
    lo, hi = 0, 8*h**6
    while hi-lo > 1:
        mid = (lo+hi)//2
        a,b = capacity(mid,h)
        if b < 1-tolerance:
            lo = mid
        elif a >= 1-tolerance:
            hi = mid
        else:
            raise ArithmeticError("Refine the capacity enclosure")
    if not capacity(lo,h)[1] < 1-tolerance <= capacity(hi,h)[0]:
        raise ArithmeticError("Unresolved marker threshold")
    return hi


def assess(hist,count,h):
    levels,freqs=hist
    if not levels or len(levels)!=len(freqs) or levels!=sorted(set(levels)) or min(levels+freqs)<=0:
        raise ValueError("Invalid occupied-bin multiplicities")
    lower, upper, best_k, best_mass = F(0),F(0),0,F(0)
    k = mass = 0
    # Between endpoints for equal counts the reported mass is affine and
    # the continuum cap concave, so the maximum gap occurs at an endpoint.
    for level,frequency in reversed(list(zip(levels,freqs))):
        k += frequency
        mass += level*frequency
        lo,hi = capacity(k,h)
        measured=F(mass,count)
        if measured-hi > lower:
            lower,best_k,best_mass = measured-hi,k,measured
        upper=max(upper,measured-lo)
    if mass!=count or upper-lower>F(1,10**14) or lower<=F(1,200)<upper:
        raise ArithmeticError("Count, enclosure width, or decision ambiguous")
    return dict(k=best_k,measured=float(best_mass),excess_lo=float(lower),excess_hi=float(upper),
                flagged=int(lower>F(1,200)))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--measurements",type=Path,default=HERE/"measurements")
    ap.add_argument("--write",type=Path)
    args=ap.parse_args()
    cfg=json.loads((HERE/"protocol3d.json").read_text())
    receipt=json.loads((args.measurements/"clouds.json").read_text())
    rows=[]
    for seed in cfg["seeds"]:
        for count in cfg["particle_counts_per_species"]:
            trial=receipt["runs"][f"{seed}_{count}"]
            for h in cfg["diagnostic_subdivisions"]:
                for step in cfg["snapshot_steps"]:
                    rows.append(dict(seed=seed,particles=count,h=h,step=step,
                                     **assess(trial["counts"][f"s{step}_h{h}"],count,h)))
    if args.write:
        with args.write.open("x",newline="") as stream:
            writer=csv.DictWriter(stream,fieldnames=list(rows[0]),lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    else:
        with (HERE/"measurements/clouds.csv").open() as stream:
            for actual,expected in zip(rows,csv.DictReader(stream),strict=True):
                if {k:str(v) for k,v in actual.items()}!=expected:
                    raise ArithmeticError("Archived 3D score differs")
    print(f"Checked {len(rows)} six-dimensional histogram scores")
    for h in cfg["diagnostic_subdivisions"]:
        print(f"{h} subdivisions per semiaxis: at least {marker_floor(h,F(1,200))} markers")


if __name__=="__main__":
    main()
