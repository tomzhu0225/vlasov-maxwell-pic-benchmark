"""Full-initial-field homogeneous Maxwell baseline with both longitudinal components retained."""
import argparse
import csv
import json
from pathlib import Path
import time
import numpy as np
from scipy import fft,special
from physical import BETA,C,EPS,LENGTH,ME,PROBES,NOMINAL,FieldTables,bump_rule,pulse_b

def smoother(x,L):
    t=np.clip((np.abs(x)-129.)/(L-1.-129.),0.,1.)
    val=np.ones_like(t)
    val[t>=1]=0.
    mask=(t>0)&(t<1)
    val[mask]=special.expit(1./t[mask]-1./(1.-t[mask]))
    return val

def initial(tables,L,h,n,b,tilt=0.):
    x=np.arange(round(2*L/h))*h-L
    if len(x)*h!=2*L:raise ValueError("nonintegral Fourier grid")
    fields=np.empty((6,)+(len(x),)*3)
    cut=smoother(x,L)
    for i in range(0,len(x),5):
        sl=slice(i,i+5)
        xyz=np.stack(np.meshgrid(x[sl],x,x,indexing="ij"),axis=-1)
        es=tables.values(xyz)*n
        mag=np.cross(BETA,es)+pulse_b(xyz,b,tilt)
        taper=cut[sl,None,None]*cut[None,:,None]*cut[None,None,:]
        fields[:3,sl]=np.moveaxis(es,-1,0)*taper
        fields[3:,sl]=np.moveaxis(mag,-1,0)*taper
    return fields

def cross_i(i,k,a):
    j,l=(i+1)%3,(i+2)%3
    return k[j]*a[l]-k[l]*a[j]

class CurlEvolution:
    def __init__(self,fields,h,workers=1):
        self.workers=workers
        self.shape=fields.shape[1:]
        axes=[2*np.pi*fft.fftfreq(n,h) for n in self.shape[:2]]
        axes.append(2*np.pi*fft.rfftfreq(self.shape[-1],h))
        # Spectral first derivatives of real arrays use a zero odd multiplier at Nyquist.
        for a,n in zip(axes,self.shape):
            if n%2==0:a[n//2]=0.
        k=[axes[0][:,None,None],axes[1][None,:,None],axes[2][None,None,:]]
        self.norm=np.sqrt(sum(q*q for q in k))
        inv=np.divide(1.,self.norm,out=np.zeros_like(self.norm),where=self.norm>0)
        kh=[inv*q for q in k]
        spectral=[fft.rfftn(v,workers=workers) for v in fields]
        self.stationary=[];self.transverse=[];self.sine=[]
        for a,other,sign in [(spectral[:3],spectral[3:],1),(spectral[3:],spectral[:3],-1)]:
            dot=sum(z*q for z,q in zip(kh,a))
            for i in range(3):
                longitudinal=kh[i]*dot
                self.stationary.append(longitudinal)
                self.transverse.append(a[i]-longitudinal)
                self.sine.append(sign*1j*cross_i(i,kh,other))

    def fields(self,t):
        c,s=np.cos(self.norm*t),np.sin(self.norm*t)
        for k in range(6):
            spectrum=self.stationary[k]+c*self.transverse[k]+s*self.sine[k]
            yield fft.irfftn(spectrum,s=self.shape,axes=(0,1,2),workers=self.workers,overwrite_x=True)

def kinetic_energy(number,f):
    u,w=bump_rule(42)
    combined=w[:,None,None]*w[None,:,None]*w[None,None,:]
    total=0.
    for center,width,fraction in [([.15,.05,.1],.15,1-f),([2,-1.5,.8],.3,f)]:
        px,py,pz=np.meshgrid(*(v+width*u for v in center),indexing="ij")
        total+=fraction*np.sum(combined*(np.sqrt(1+px*px+py*py+pz*pz)-1))
    return number*ME*C*C*total

def simpson_weights(n,h):
    if (n-1)%2:raise ValueError("Simpson quadrature needs an even number of intervals")
    w=np.ones(n);w[1:-1:2]=4.;w[2:-1:2]=2.
    return h*w/3

def lattice_value(field,point,L,h):
    q=(point+L)/h
    left=np.floor(q).astype(int)-2
    indices=[np.arange(i,i+6) for i in left]
    w=[]
    for v,ix in zip(q,indices):
        w.append(np.array([np.prod([(v-x)/(k-x) for x in ix if x!=k]) for k in ix]))
    return np.einsum("i,j,k,ijk->",*w,field[np.ix_(*indices)],optimize=True)

def measure(tables,L,h,number,tesla,f,angle,workers):
    start=time.perf_counter()
    given=initial(tables,L,h,number/NOMINAL,tesla,angle)
    init_s=time.perf_counter()-start
    tick=time.perf_counter()
    propagation=CurlEvolution(given,h,workers)
    del given
    fft_s=time.perf_counter()-tick
    w=simpson_weights(round(160/h)+1,h)
    lo=round((L-80)/h);inner=(slice(lo,lo+len(w)),)*3
    if abs(lo*h-(L-80))>1e-10:raise ValueError("cube endpoints must be grid nodes")
    factor=.5*EPS*C*C*LENGTH**3
    kin=kinetic_energy(number,f)
    rows=[]
    for t in range(49):
        energy=0.
        for i,value in enumerate(propagation.fields(t)):
            energy+=factor*np.einsum("i,j,k,ijk->",w,w,w,value[inner]**2,optimize=True)
            if i==5:probe=[lattice_value(value,q,L,h) for q in PROBES]
        rows.append(dict(light_mm=t,H_J=float(energy+kin),field_J=float(energy),kinetic_J=kin,
                         Bz_positive_T=float(probe[0]),Bz_reflected_T=float(probe[1])))
    wall=time.perf_counter()-start
    return rows,dict(grid_halfwidth_mm=L,spacing_mm=h,workers=workers,number=number,tesla=tesla,
                     hot_fraction=f,tilt=angle,initial_field_sampling_s=init_s,initial_transforms_s=fft_s,
                     propagation_and_output_reduction_s=wall-init_s-fft_s,cold_run_s=wall)

def verify():
    n=32;h=2.;u=2*np.pi*np.arange(n)/n
    x=np.broadcast_to(u[:,None,None],(n,n,n))
    fields=np.zeros((6,n,n,n))
    fields[0]=.3*np.sin(x)
    fields[1]=fields[5]=np.cos(x)
    evo=CurlEvolution(fields,h)
    error=0.
    for tau in [0.,1.3,4.,17.]:
        expected=[fields[0],np.cos(x-2*np.pi*tau/(n*h)),0.,0.,0.,np.cos(x-2*np.pi*tau/(n*h))]
        error=max(error,max(np.max(abs(a-b)) for a,b in zip(evo.fields(tau),expected)))
    if error>2e-14:raise RuntimeError(f"analytic longitudinal/traveling wave test failed {error}")
    return float(error)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("tables",type=Path);p.add_argument("out",type=Path)
    p.add_argument("--halfwidth",type=float,default=160)
    p.add_argument("--spacing",type=float,default=4)
    p.add_argument("--workers",type=int,default=1)
    p.add_argument("--number",type=int,default=int(NOMINAL))
    p.add_argument("--tesla",type=float,default=.05)
    p.add_argument("--hot-fraction",type=float,default=.4)
    p.add_argument("--angle",type=float,default=0.)
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    error=verify()
    rows,stats=measure(FieldTables(a.tables),a.halfwidth,a.spacing,a.number,a.tesla,a.hot_fraction,a.angle,a.workers)
    with (a.out/"trace.csv").open("w",newline="") as file:
        out=csv.DictWriter(file,fieldnames=rows[0],lineterminator="\n");out.writeheader();out.writerows(rows)
    stats["analytic_commission_max_abs"]=error
    (a.out/"timing.json").write_text(json.dumps(stats,indent=2)+"\n")
    print(json.dumps(stats,indent=2))
