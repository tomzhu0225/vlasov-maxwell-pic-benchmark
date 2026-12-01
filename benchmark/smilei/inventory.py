"""Expand the recorded prospective cases into named, explicit Smilei configurations."""
from pathlib import Path
import json
from physical import BUNIT

def requested(protocol):
    p=json.loads(Path(protocol).read_text())
    cases=p["cases"]
    out={}
    def add(label,case,L,h,dt=1.,per=16384,seed=None,**more):
        cfg=dict(case=case["id"],number=int(case["number"]),tesla=float(case["tesla"]),
                 hot_fraction=float(case["hot_fraction"]),seed=case["seed"] if seed is None else seed,
                 L=float(L),h=float(h),dt=float(dt),per_population=per,Bunit_T=BUNIT,**more)
        name=f'{label}-{case["id"]}-L{L:g}-h{h:g}'
        out[name]=cfg
    for L in [80,160]:
        for h in [5,4,2.5]: add("nominal",cases[0],L,h)
    for case in cases[1:]:
        for h in [5,4]: add("transfer",case,160,h)
    add("step",cases[0],160,4,dt=.5)
    add("loading",cases[0],160,4,per=65536)
    add("seed",cases[0],160,4,seed=1729)
    add("domain",cases[0],120,5)
    for angle,tag in [(30.,"plus30"),(-30.,"minus30")]:
        for h in [5,4,2.5]: add("tilt-"+tag,cases[0],160,h,tilt=angle)
    return out
