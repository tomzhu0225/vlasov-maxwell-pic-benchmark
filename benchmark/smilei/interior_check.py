"""Independent interior self-field quadrature on rectangular pyramids with their apex at the probe."""
import argparse
import itertools
import json
import time
from pathlib import Path
import numpy as np
from scipy.special import roots_legendre
from physical import BETA, C, EPS, FieldTables, LENGTH, NOMINAL, QE, RADII, bump


def reference(points, order):
    nodes, weights = roots_legendre(order)
    u, w = (nodes + 1)/2, weights/2
    t, s, r = np.meshgrid(u, u, u, indexing="ij", sparse=True)
    area = w[:, None] * w[None, :]
    norm_nodes, norm_weights = roots_legendre(256)
    normalization = np.prod(RADII) * np.dot(norm_weights, bump(norm_nodes))**3
    det = 1 - np.dot(BETA, BETA)
    scale = NOMINAL*QE/(4*np.pi*EPS*C*LENGTH**2*np.sqrt(det)*normalization)
    output = []
    for x in np.asarray(points):
        if np.any(np.abs(x) > RADII):
            raise ValueError("The interior rule expects a point inside the closed support box")
        integral = np.zeros(3)
        for ends in itertools.product([-1, 1], repeat=3):
            edges = np.asarray(ends) * RADII - x
            jacobian = np.abs(np.prod(edges))
            if jacobian == 0:
                continue
            for face in range(3):
                directions = [None]*3
                directions[face] = np.full((1,order,order),edges[face])
                directions[(face+1)%3] = np.broadcast_to(edges[(face+1)%3]*s, (1,order,order))
                directions[(face+2)%3] = np.broadcast_to(edges[(face+2)%3]*r, (1,order,order))
                inner = sum(q*q for q in directions) + sum(BETA[i]*q for i,q in enumerate(directions))**2/det
                density = np.ones((order,order,order))
                for i,q in enumerate(directions):
                    density *= bump((x[i]+t*q)/RADII[i])
                radial_mean = np.einsum("i,ijk->jk",w,density)
                surface = -jacobian*radial_mean*area/inner[0]**1.5
                integral += [np.sum(q[0]*surface) for q in directions]
        output.append(scale*integral)
    return np.asarray(output)


def check(tables):
    points=[[0.,0.,0.],[1.25,-.625,1.875],[7.,4.,-3.],[-8.,3.,6.],
            [15.,-11.,9.],[19.,0.,0.],[0.,14.,0.],[0.,0.,11.],[20.,3.,-2.],
            [-14.35,8.12,4.77],[-.62,-9.19,7.13],[12.345,-4.321,-8.765]]
    tic=time.perf_counter()
    low,high=reference(points,36),reference(points,64)
    fft=FieldTables(tables).values(points)
    scale=float(np.max(np.linalg.norm(high,axis=1)))
    return dict(points_mm=points,duffy36_T=low.tolist(),duffy64_T=high.tolist(),
                tabulated_fft_T=fft.tolist(),scale_T=scale,
                max_refinement_T=float(np.max(np.linalg.norm(high-low,axis=1))),
                max_difference_T=float(np.max(np.linalg.norm(fft-high,axis=1))),
                max_difference_relative_peak=float(np.max(np.linalg.norm(fft-high,axis=1))/scale),
                unit="E/c in tesla",seconds=time.perf_counter()-tic,certified=False)


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("tables",type=Path)
    ap.add_argument("output",type=Path)
    a=ap.parse_args()
    a.output.write_text(json.dumps(check(a.tables),indent=2)+"\n")
