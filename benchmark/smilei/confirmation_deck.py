"""Native output adapter for two box energies and the full pair of magnetic traces."""
import json
import os
from pathlib import Path
import numpy as np

src=Path(os.environ["SMILEI_BENCHMARK_SRC"])
settings=json.loads((Path(os.environ["PLASMA_RUN"])/"input.json").read_text())
original_diagnostic=DiagFields

def compact_fields(**kwargs):
    if kwargs["fields"]!=["Ex","Ey","Ez","Bx_m","By_m","Bz_m"]:
        return original_diagnostic(**kwargs)
    step=round(1/settings["dt"])
    original_diagnostic(**dict(kwargs,every=48*step))
    for sign in [1,-1]:
        point=sign*np.array([55.,40.,40.])
        floor=np.floor((point+settings["L"])/settings["h"]+np.array([.5,.5,0.])).astype(int)
        selection=tuple(slice(int(q),int(q+2)) for q in floor)
        original_diagnostic(every=step,fields=["Bz_m"],subgrid=selection)

scope=dict(globals(),DiagFields=compact_fields)
exec(compile((src/"mechanism_deck.py").read_text(),str(src/"mechanism_deck.py"),"exec"),scope)
