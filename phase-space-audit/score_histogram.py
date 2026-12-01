"""Bound incompatible reported mass for arbitrary cell volumes and initial density envelopes."""
import argparse
import csv
from fractions import Fraction as F
import json
from pathlib import Path


def rational(v):
    # JSON decimal tokens are read as strings; Python callers can also pass a Fraction.
    if isinstance(v,float):
        raise ValueError("Pass exact rational strings, decimal strings or integers")
    return F(v)


def limits_from_envelope(spec, total):
    """Upper limits on initial excess mass at the corners of its piecewise-linear majorant."""
    tail = rational(spec["tail_mass_upper"])
    if not 0 <= tail <= total:
        raise ValueError("Tail mass must be bounded between zero and the total mass")
    groups = {}
    for entry in spec["density_caps"]:
        high,vol = rational(entry["density_upper"]),rational(entry["volume"])
        if high < 0 or vol <= 0:
            raise ValueError("Initial cells need nonnegative density bounds and positive volumes")
        groups[high] = groups.get(high,F(0))+vol
    limits = [(F(0),total)]
    mass_above = vol_above = F(0)
    for level,volume in sorted(groups.items(),reverse=True):
        limits.append((level,tail+mass_above-level*vol_above))
        mass_above += level*volume
        vol_above += volume
    if mass_above + tail + rational(spec.get("initial_positive_error",0)) < total:
        raise ValueError("The initial envelope cannot accommodate the specified mass")
    return limits


def score(spec, cells):
    """Cells are disjoint; mass_lower is a lower bound on the reported bin mass."""
    total = rational(spec["total_mass"])
    preparation = rational(spec.get("initial_positive_error",0))
    if preparation < 0:
        raise ValueError("Initial preparation uncertainty must be nonnegative")
    if total <= 0 or ("density_caps" in spec) == ("excess_caps" in spec):
        raise ValueError("Specify positive total_mass and exactly one type of initial envelope")
    if "density_caps" in spec:
        limits = limits_from_envelope(spec,total)
    else:
        limits = [(F(0),total)] + [(rational(e["level"]),rational(e["excess_upper"])) for e in spec["excess_caps"]]
    if any(level<0 or bound<0 for level,bound in limits):
        raise ValueError("Initial excess bounds and density levels must be nonnegative")
    limits=[(level,bound+preparation) for level,bound in limits]+[(F(0),total)]
    ordered = []
    ids = set()
    for row in cells:
        m,v = rational(row["mass_lower"]),rational(row["volume"])
        if v<=0 or row["id"] in ids:
            raise ValueError("Readout cells need positive volumes and distinct identifiers")
        ids.add(row["id"])
        ordered.append((m/v,m,v,row["id"]))
    ordered.sort(key=lambda entry:entry[0],reverse=True)
    i=0
    mass=volume=F(0)
    best_gap=F(0)
    witness=(0,F(0),F(0),None,F(0))
    for level,bound in sorted(limits,reverse=True):
        while i<len(ordered) and ordered[i][0]>level:
            _,m,v,_=ordered[i]
            mass+=m
            volume+=v
            i+=1
        upper=level*volume+bound
        if mass-upper>best_gap:
            best_gap=mass-upper
            witness=i,mass,volume,level,upper
    count,mass,volume,level,upper=witness
    return dict(excess_lower=str(best_gap),fraction_of_total=str(best_gap/total),
                bins=count,volume=str(volume),reported_mass_lower=str(mass),
                continuum_mass_upper=str(upper),level=None if level is None else str(level),
                ids=[entry[3] for entry in ordered[:count]])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference",type=Path)
    parser.add_argument("readout",type=Path,help="CSV with id,volume,mass_lower")
    args=parser.parse_args()
    spec=json.loads(args.reference.read_text(),parse_float=str)
    with args.readout.open() as stream:
        result=score(spec,csv.DictReader(stream))
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
