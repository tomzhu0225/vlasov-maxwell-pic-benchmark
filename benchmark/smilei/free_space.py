"""Generate two compact tables for the free-space anisotropic Poisson field."""
import argparse
import json
import time
from pathlib import Path
import numpy as np
from scipy import fft, ndimage
from physical import BETA, C, EPS, LENGTH, NOMINAL, QE, RADII, bump_rule

def make(folder,name,n,d,radius,cutoff,workers,stride=1):
    tic=time.perf_counter()
    side=n*d
    far=(np.sqrt(3)*radius*d*stride+np.linalg.norm(RADII))/np.sqrt(1.-BETA@BETA)
    assert far < cutoff < side-radius*d*stride-max(RADII)
    k=2*np.pi*fft.fftfreq(n,d)
    k_last=2*np.pi*fft.rfftfreq(n,d)
    x,w=bump_rule(256)
    axes=[k[:,None,None],k[None,:,None],k_last[None,None,:]]
    f=[np.cos(a*frequency[:,None]*x)@w for a,frequency in zip(RADII,[k,k,k_last])]
    beta_k=sum(b*q for b,q in zip(BETA,axes))
    norm2=sum(q*q for q in axes)-beta_k**2
    # R^2/2 * sinc^2(R sqrt(k^T A k)/2) is the analytic transform of the cut kernel.
    g=.5*cutoff**2*np.sinc(cutoff*np.sqrt(norm2)/(2*np.pi))**2
    del norm2
    g *= f[0][:,None,None]*f[1][None,:,None]*f[2][None,None,:]
    scale=NOMINAL*QE/(C*EPS*LENGTH**2*d**3)
    take=(np.arange(-radius,radius+1)*stride)%n
    dest=np.lib.format.open_memmap(folder/(name+".npy"),mode="w+",dtype="f8",
                                   shape=(3,)+(2*radius+1,)*3)
    for i in range(3):
        spec=-1j*(axes[i]-BETA[i]*beta_k)*g
        # An even discrete grid has no independent sine at the Nyquist planes.
        spec[n//2,:,:]=0
        spec[:,n//2,:]=0
        spec[:,:,n//2]=0
        real=fft.irfftn(spec,s=(n,n,n),axes=(0,1,2),workers=workers,overwrite_x=True)
        cropped=real[np.ix_(take,take,take)]*scale
        dest[i]=ndimage.spline_filter(cropped,order=3,mode="mirror")
        del spec,real
    dest.flush()
    meta=dict(fft_size=n,fft_spacing_mm=d,spacing_mm=d*stride,radius_points=radius,cutoff_mm=cutoff,
              source_target_bound_mm=far,nearest_periodic_image_lower_mm=side-radius*d*stride-max(RADII),
              seconds=time.perf_counter()-tic)
    (folder/(name+".json")).write_text(json.dumps(meta,indent=2)+"\n")
    print(name,meta,flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    p.add_argument("--workers",type=int,default=4)
    args=p.parse_args()
    args.folder.mkdir(parents=True,exist_ok=True)
    make(args.folder,"inner",360,.625,80,145.,args.workers)
    make(args.folder,"outer",600,1.25,82,460.,args.workers,stride=2)
