"""Post-protocol isolation, compatibility and space-time refinement experiments."""
from pathlib import Path
from inventory import requested

def experiments(protocol):
    base=requested(protocol)["nominal-C07-L160-h5"]
    configs={}
    for h in [5.,4.,2.5]:
        for variant,update in [
                ("pulse",dict(number=0,particles=False)),("source",dict(tesla=0.)),
                ("pulse-curl",dict(number=0,particles=False,pulse_sampling="curl")),
                ("pulse-project",dict(number=0,particles=False,pulse_sampling="projection")),
                ("full-curl",dict(pulse_sampling="curl")),("full-project",dict(pulse_sampling="projection"))]:
            configs[f"mechanism-{variant}-h{h:g}"]=dict(base,h=h,**update)
    for h in [2.5,2.,1.25]:
        for dt in [.5,.25,.125]:
            for variant,sampling in [("point","point"),("project","projection")]:
                configs[f"refine-{variant}-h{h:g}-dt{dt:g}"]=dict(base,h=h,dt=dt,pulse_sampling=sampling)
    return configs
