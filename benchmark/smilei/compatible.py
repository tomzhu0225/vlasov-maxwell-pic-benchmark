"""Two independent, Yee-compatible initializations of the axial magnetic pulse."""
import numpy as np

def projected_plane(h,L):
    # The period is larger than the native grid, including its guards. The Gaussian
    # at the periodic boundary has magnitude below exp(-60) for all tested h.
    n=2*int(np.ceil(max(224.,L+8*h)/h))
    period=n*h
    a=np.arange(n)*h-period/2
    x,y=np.meshgrid(a,a,indexing="ij")
    sigma=20.
    def gaussian(x,y):return np.exp(-(x*x+y*y)/(2*sigma**2))
    bx=-(y-.5*h)/sigma*gaussian(x,y-.5*h)
    by=(x-.5*h)/sigma*gaussian(x-.5*h,y)
    transform=[np.fft.fft2(q) for q in (bx,by)]
    d=1.-np.exp(-2j*np.pi*np.fft.fftfreq(n))
    dx,dy=d[:,None],d[None,:]
    norm=(abs(dx)**2+abs(dy)**2)
    norm[0,0]=1.
    residual=dx*transform[0]+dy*transform[1]
    return [np.fft.ifft2(v-np.conj(a)*residual/norm).real for v,a in zip(transform,[dx,dy])],period

def pulse_difference(kind,h,L):
    sigma=20.
    if kind=="projection": plane,period=projected_plane(h,L)
    elif kind!="curl":raise ValueError(kind)
    def correction(i,x,y,z):
        if i==2:return 0.
        def g(x,y):
            return np.exp(-(x*x+y*y)/(2*sigma**2))
        old=((-y if i==0 else x)/sigma)*g(x,y)
        if kind=="projection":
            # Bx is dual in y and By is dual in x. Both are dual in z.
            a=np.rint((x+period/2)/h+(.5 if i==1 else 0.)).astype(np.intp)
            b=np.rint((y+period/2)/h+(.5 if i==0 else 0.)).astype(np.intp)
            new=plane[i][a % len(plane[i]), b % len(plane[i])]
        elif i==0:
            new=sigma*(g(x,y+.5*h)-g(x,y-.5*h))/h
        else:
            new=-sigma*(g(x+.5*h,y)-g(x-.5*h,y))/h
        return (new-old)*np.exp(-z*z/(2*sigma**2))
    return correction
