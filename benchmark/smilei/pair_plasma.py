"""Independent two-species counterstreaming input and exact pair-loading symmetries."""
import numpy as np
from scipy import stats
from physical import BETA,BUNIT,NOMINAL,NUNIT,RADII,boris,inverse_bump

def pair_cases():
    out={}
    for L in [80.,160.]:
        for h in [5.,4.,2.5]:
            out[f"pair-L{L:g}-h{h:g}"]=dict(case="neutral-pair",number=int(NOMINAL),tesla=0.,
                hot_fraction=.4,seed=1103,L=L,h=h,dt=1.,per_population=16384,Bunit_T=BUNIT,
                pair=True,species=["pos_cold","pos_hot","neg_cold","neg_hot"])
    return out

def pair_markers(config,tables):
    m=config["per_population"]
    exp=int(np.log2(m))
    if 2**exp!=m:raise ValueError("population must be a power of two")
    result={}
    for i,(name,center,width,frac) in enumerate([
            ("cold",[.15,.05,.1],.15,.6),("hot",[2.,-1.5,.8],.3,.4)]):
        points=stats.qmc.Sobol(d=6,scramble=True,seed=config["seed"]+i).random_base2(exp)
        u=inverse_bump(points)
        x=u[:,:3]*RADII
        p=np.array(center)+width*u[:,3:]
        magnetic=np.cross(BETA,tables.values(x))/BUNIT
        weight=config["number"]*frac/(2*NUNIT*m)
        for sign,label in [(1,"pos"),(-1,"neg")]:
            key=label+"_"+name
            result["x_"+key]=np.ascontiguousarray(np.vstack([(x+config["L"]).T,np.full(m,weight)]))
            result["p_"+key]=np.ascontiguousarray(boris(sign*p,np.zeros_like(x),sign*magnetic,
                                                        -config["dt"]/2).T)
    return result
