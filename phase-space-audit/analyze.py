"""Score every prefix of a sorted diagnostic with exact integer arithmetic."""
import argparse
import csv
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
from eulerian import trajectory

HERE = Path(__file__).resolve().parent


def cap(volume_per_length):
    s = min(F(1), volume_per_length)
    return (35*s - 35*s**3 + 21*s**5 - 5*s**7)/16


def score(values, mass_scale):
    """Values times mass_scale are fractions of the initial continuum mass."""
    ordered = np.sort(values.ravel())[::-1]
    n = len(ordered)
    if values.dtype.kind in "iu":
        entries = map(int, ordered)
        denom = 1
    else:
        ratios = [float(v).as_integer_ratio() for v in ordered]
        denom = max(q for _,q in ratios)
        entries = (p*(denom//q) for p,q in ratios)
    # k cells occupy 8k/n units of phase area per unit spatial length.
    cap_den = 16*n**7
    mass_den = denom*mass_scale.denominator
    mass_factor = mass_scale.numerator*cap_den
    n2, n4, n6 = n**2, n**4, n**6
    total, biggest, k_best, mass_best = 0, 0, 0, 0
    for k, count in enumerate(entries,1):
        total += count
        a = min(n,8*k)
        cap_num = a*(35*n6+a*a*(-35*n4+a*a*(21*n2-5*a*a)))
        gap = total*mass_factor-cap_num*mass_den
        if gap > biggest:
            biggest, k_best, mass_best = gap,k,total
    gap = F(biggest,cap_den*mass_den)
    mass = F(mass_best,denom)*mass_scale
    limit = cap(F(8*k_best,n))
    if mass-limit != gap:
        raise ArithmeticError("Independent fractional evaluation disagrees with integer scan")
    unit = mass_scale*n/8
    return dict(k=k_best, measured=float(mass), upper=float(limit), excess=float(gap),
                flagged=int(gap > F(1,200)), mass_error=float(abs(F(total,denom)*mass_scale-1)),
                min_density=float(ordered[-1])*float(unit), max_density=float(ordered[0])*float(unit))


def rows(cfg, folder):
    for family in cfg["families"]:
        for nx,np_ in cfg["eulerian"]["meshes"]:
            for method in cfg["eulerian"]["methods"]:
                snapshots = trajectory(nx,np_,cfg["eulerian"]["step"],family,method)
                for t,(f,energy,field) in zip(cfg["times"],snapshots,strict=True):
                    yield dict(solver=method,family=family,nx=nx,np=np_,ppc=0,seed=0,t=t,
                               energy=energy,peak_field=field,edge_density=np.max(np.abs(f[:,[0,-1]])),
                               **score(f,F(8,nx*np_)))
    archive = folder/"smilei.npz"
    binding = json.loads((folder/"native.json").read_text())
    if sha256(archive.read_bytes()).hexdigest() != binding["readout_sha256"]:
        raise ValueError("Smilei readout digest mismatch")
    with np.load(archive) as data:
        for family in cfg["families"]:
            for seed in cfg["smilei"]["scramble_seeds"]:
                for ppc in cfg["smilei"]["particles_per_cell"]:
                    label = f"{family}_{seed}_{ppc}"
                    particle_count = binding["runs"][label]["particles"]
                    if particle_count != 64*ppc:
                        raise ValueError("Incorrect particle count")
                    for nx,np_ in cfg["smilei"]["diagnostic_grids"]:
                        for t in cfg["times"]:
                            raw = data[label+"_counts"][t]
                            f = raw.reshape(nx,64//nx,np_,128//np_).sum(axis=(1,3))
                            if f.sum() != particle_count:
                                raise ValueError("Incomplete native readout")
                            yield dict(solver="Smilei",family=family,nx=nx,np=np_,ppc=ppc,seed=seed,t=t,
                                       energy=data[label+"_energy"][t]/8,peak_field=data[label+"_peak_field"][t],
                                       edge_density=np.max(f[:,[0,-1]])*nx*np_/(8*particle_count),
                                       **score(f,F(1,particle_count)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--measurements",type=Path,default=HERE/"measurements")
    parser.add_argument("--write", type=Path, help="Write a fresh CSV instead of checking the archived one")
    args = parser.parse_args()
    cfg = json.loads((HERE/"protocol.json").read_text())
    all_rows = list(rows(cfg,args.measurements))
    if args.write:
        with args.write.open("x",newline="") as stream:
            writer = csv.DictWriter(stream,fieldnames=list(all_rows[0]),lineterminator="\n")
            writer.writeheader()
            writer.writerows(all_rows)
    else:
        with (HERE/"measurements/snapshots.csv").open() as stream:
            for actual,expected in zip(all_rows,csv.DictReader(stream),strict=True):
                for key,val in actual.items():
                    if key in ("solver","family"):
                        equal = val == expected[key]
                    elif key in ("ppc","seed","nx","np","k","t","flagged"):
                        # A machine-roundoff tie at zero can select any prefix.
                        equal = int(expected[key]) == val or (key=="k" and float(expected["excess"])<1e-13 and actual["excess"]<1e-13)
                    elif key in ("measured","upper") and actual["excess"]<1e-13 and float(expected["excess"])<1e-13:
                        equal = True
                    else:
                        equal = np.isclose(val,float(expected[key]),rtol=1e-9,atol=1e-12)
                    if not equal:
                        raise ValueError((key,val,expected,actual))
    print(f"Scored {len(all_rows)} diagnostic snapshots")


if __name__=="__main__":
    main()
