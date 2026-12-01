"""Add the recorded optional pulse sampling to the unchanged primary namelist."""
import os
import json
from pathlib import Path
import sys

here=Path(os.environ["SMILEI_BENCHMARK_SRC"])
sys.path.insert(0,str(here))
from compatible import pulse_difference

settings=json.loads((Path(os.environ["PLASMA_RUN"])/"input.json").read_text())
method=settings.get("pulse_sampling","point")
if method=="point":
    exec(compile((here/"plasma.py").read_text(),str(here/"plasma.py"),"exec"),globals())
else:
    if settings.get("tilt",0.)!=0.:raise ValueError("axial corrections require zero tilt")
    adjust=pulse_difference(method,settings["h"],settings["L"])
    real_external=ExternalField
    def external(field,profile):
        if field.startswith("B") and field[1]!="z":
            i="xyz".index(field[1])
            def changed(x,y,z):
                L=settings["L"]
                return profile(x,y,z)+settings["tesla"]/settings["Bunit_T"]*adjust(i,x-L,y-L,z-L)
            return real_external(field=field,profile=changed)
        return real_external(field=field,profile=profile)
    space=dict(globals(),ExternalField=external)
    exec(compile((here/"plasma.py").read_text(),str(here/"plasma.py"),"exec"),space)
