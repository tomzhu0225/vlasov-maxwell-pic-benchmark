"""One-dimensional relativistic electrostatic benchmark with conservative phase remapping."""
import numpy as np
from scipy.special import betainc


def initial_cells(nx, np_, family):
    """Exact beta-profile integrals in momentum, 12-point Gauss rule in each spatial cell."""
    dx, dp = 8/nx, 8/np_
    x = (np.arange(nx)+0.5)*dx
    edges = np.arange(np_+1)*dp-4
    f = np.zeros((nx,np_))
    beams = [(0.,0.5,1.)] if family == "single" else [(-1.,0.25,0.5),(1.,0.25,0.5)]
    nodes, weights = np.polynomial.legendre.leggauss(12)
    for node, weight in zip(nodes,weights):
        drift = 0.6*np.sin((x+node*dx/2)*np.pi/4)
        for center, width, mass in beams:
            y = np.clip((edges[None,:]-drift[:,None]-center+width)/(2*width),0,1)
            cdf = betainc(4,4,y)
            tail = betainc(4,4,1-y)
            fractions = np.where(y[:,:-1] > 0.5, -np.diff(tail), np.diff(cdf))
            f += weight*mass/(2*dp)*fractions
    return f


def translate(a, shifts, axis, limiter):
    """Translate each line by its signed displacement in grid cells."""
    lines = np.moveaxis(a,axis,0)
    integer = np.floor(shifts).astype(int)
    c = shifts-integer
    row = (np.arange(len(lines))[:,None]-integer[None,:]) % len(lines)
    values = lines[row,np.arange(lines.shape[1])]
    left = values-np.roll(values,1,axis=0)
    right = np.roll(values,-1,axis=0)-values
    al, ar = np.abs(left), np.abs(right)
    if limiter == "superbee":
        magnitude = np.maximum(np.minimum(2*al,ar), np.minimum(al,2*ar))
    elif limiter == "mc":
        magnitude = np.minimum(np.minimum(2*al,2*ar),(al+ar)/2)
    else:
        raise ValueError(limiter)
    slope = np.where(left*right > 0, np.sign(left)*magnitude, 0)
    flux = c*(values+(1-c)*slope/2)
    return np.moveaxis(values-(flux-np.roll(flux,1,axis=0)),0,axis)


def trajectory(nx, np_, dt, family, limiter):
    dx, dp = 8/nx, 8/np_
    p = (np.arange(np_)+0.5)*dp-4
    velocity = p/np.sqrt(1+p*p)
    kinetic = np.sqrt(1+p*p)-1
    wave = 2*np.pi*np.fft.rfftfreq(nx,dx)
    wave[0] = 1
    wave[-1] = 1

    def electric(f):
        rho = np.fft.rfft(1-dp*np.sum(f,axis=1))
        rho[[0,-1]] = 0
        return np.fft.irfft(rho/(1j*wave),n=nx)

    f = initial_cells(nx,np_,family)
    for step in range(round(12/dt)+1):
        if step % round(1/dt) == 0:
            e = electric(f)
            energy = dp*np.mean(f@kinetic) + np.mean(e**2)/2
            yield f, float(energy), float(np.max(np.abs(e)))
        if step == round(12/dt):
            break
        f = translate(f,dt/2*velocity/dx,0,limiter)
        f = translate(f,-dt*electric(f)/dp,1,limiter)
        f = translate(f,dt/2*velocity/dx,0,limiter)
