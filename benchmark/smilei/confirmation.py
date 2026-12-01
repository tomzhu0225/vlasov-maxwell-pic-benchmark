"""Fixed secondary case matrix. The three meshes share the charge realization."""
from fractions import Fraction
import json
from pathlib import Path
from physical import BUNIT
def confirmation_cases():
    plan=json.loads((Path(__file__).resolve().parents[1]/"confirmation-plan.json").read_text())
    result={}
    for row in plan["cases"]:
        for label,h,dt in [("coarse",5.,1.),("medium",2.5,.5),("fine",1.25,.125)]:
            name="confirm-"+row["id"]+"-"+label
            result[name]=dict(case=row["id"],number=row["number"],tesla=float(Fraction(row["tesla"])),
                hot_fraction=float(Fraction(row["hot_fraction"])),seed=row["seed"],h=h,dt=dt,L=160.,
                per_population=16384,Bunit_T=BUNIT,pulse_sampling="projection",confirmation=True)
    return result
