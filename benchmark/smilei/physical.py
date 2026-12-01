"""SI definition and independent samples of the benchmark's smooth initial data."""
import numpy as np
from scipy import integrate, ndimage, special, stats

C = 299792458.
QE = 1.602176634e-19
EPS = 8.8541878188e-12
ME = 9.1093837139e-31
LENGTH = .001
OMEGA = C/LENGTH
BUNIT = ME*OMEGA/QE
NUNIT = EPS*ME*OMEGA**2/QE**2 * LENGTH**3
JUNIT = NUNIT*ME*C**2
BETA = np.array([float.fromhex(x) for x in
                 ("0x1.b6a0cdbaa5c9ap-2","-0x1.f14a7023562bcp-3","0x1.8714c9b505671p-3")])
RADII = np.array([20., 15., 12.])
NOMINAL = 2e11
PROBES = np.array([[55.,40.,40.],[-55.,-40.,-40.]])

def bump(u):
    u = np.asarray(u)
    v = np.zeros_like(u, dtype=float)
    inside = np.abs(u)<1.
    v[inside] = np.exp(1.-1./(1.-u[inside]**2))
    return v

def bump_rule(order):
    x,w = special.roots_legendre(order)
    w *= bump(x)
    return x,w/w.sum()

def direct_electric(points, order=32):
    """Product Gauss quadrature, for exterior evaluation only. Return E/c in tesla."""
    x,w = bump_rule(order)
    y = np.stack(np.meshgrid(*(x*a for a in RADII),indexing="ij"),axis=-1).reshape(-1,3)
    weights = (w[:,None,None]*w[None,:,None]*w[None,None,:]).ravel()
    det = 1.-np.dot(BETA,BETA)
    scale = NOMINAL*QE/(4*np.pi*EPS*C*LENGTH**2*np.sqrt(det))
    values = []
    for point in np.atleast_2d(points):
        v = point-y
        r2 = (v*v).sum(axis=1)+(v@BETA)**2/det
        values.append(scale*((weights/r2**1.5)@v))
    return np.asarray(values)

def pulse_b(xyz, amplitude, tilt=0.):
    """Initial magnetic field on arrays of positions in mm. Return tesla."""
    q = np.asarray(xyz)/20.
    a = np.deg2rad(tilt)
    axis = np.array([np.sin(a),0.,np.cos(a)])
    return amplitude*np.cross(axis,q)*np.exp(-.5*np.sum(q*q,axis=-1))[...,None]

def inverse_bump(u):
    grid = np.linspace(-1.,1.,65537)
    cdf = integrate.cumulative_trapezoid(bump(grid),grid,initial=0.)
    return np.interp(u,cdf/cdf[-1],grid)

def boris(p, e, b, dt):
    """Relativistic rotation, with normalized fields and time, at fixed position."""
    minus = p+.5*dt*e
    t = (.5*dt/np.sqrt(1.+np.sum(minus*minus,axis=-1)))[...,None]*b
    s = 2.*t/(1.+np.sum(t*t,axis=-1))[...,None]
    return minus+np.cross(minus+np.cross(minus,t),s)+.5*dt*e

def particles(config, tables):
    result = {}
    m = int(config["per_population"])
    exp = int(np.log2(m))
    if 2**exp != m: raise ValueError("Sobol populations must be powers of two")
    for i,(label,center,width,frac) in enumerate([
        ("cold",[.15,.05,.1],.15,1.-float(config["hot_fraction"])),
        ("hot",[2.,-1.5,.8],.3,float(config["hot_fraction"]))]):
        points = stats.qmc.Sobol(d=6,scramble=True,seed=int(config["seed"])+i).random_base2(exp)
        samples=inverse_bump(points)
        x = samples[:,:3]*RADII
        p = np.array(center)+width*samples[:,3:]
        es = tables.values(x)*float(config["number"])/NOMINAL
        b = np.cross(BETA,es)+pulse_b(x,float(config["tesla"]),config.get("tilt",0.))
        raw = boris(p,es/BUNIT,b/BUNIT,-float(config["dt"])/2)
        w = float(config["number"])*frac/(NUNIT*m)
        result["x_"+label] = np.ascontiguousarray(np.vstack([(x+config["L"]).T, np.full(m,w)]))
        result["p_"+label] = np.ascontiguousarray(raw.T)
    return result

class FieldTables:
    """Cubic spline coefficients for two oversampled free-space transforms."""
    def __init__(self,folder):
        import json
        from pathlib import Path
        self.folder=Path(folder)
        self.levels=[]
        for name in ["inner","outer"]:
            meta=json.loads((self.folder/(name+".json")).read_text())
            coeff=np.load(self.folder/(name+".npy"),mmap_mode="r")
            self.levels.append((meta["spacing_mm"],meta["radius_points"],coeff))

    def component(self,xyz,i):
        x=np.asarray(xyz,dtype=float)
        flat=x.reshape(-1,3)
        size=np.max(np.abs(flat),axis=1)
        a=np.clip((size-32.)/8.,0.,1.)
        a=a*a*(3.-2.*a)
        result=np.zeros(len(flat))
        for w,(d,n,coeff) in zip((1.-a,a),self.levels):
            use=w>0
            if np.any(use):
                coord=flat[use].T/d+n
                if np.any(coord<1) or np.any(coord>2*n-1):
                    raise ValueError("field table domain exceeded")
                result[use] += w[use]*ndimage.map_coordinates(coeff[i],coord,order=3,
                                                              mode="mirror",prefilter=False)
        return result.reshape(x.shape[:-1])

    def values(self,xyz):
        return np.stack([self.component(xyz,i) for i in range(3)],axis=-1)
