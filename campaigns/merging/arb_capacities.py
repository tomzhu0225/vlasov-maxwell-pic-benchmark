#!/usr/bin/env python3
"""Generate rigorous outward-rounded rational excess_caps using python-flint (Arb ball arithmetic).

Produces exact Fraction-compatible JSON specifications for unmodified phase-space-audit/score_histogram.py:
  1. 4D uniform-in-x x 3D isotropic Gaussian (WarpX official resampling benchmarks)
  2. 4D uniform-in-x x 3D relativistic Maxwell-Juttner theta=100/511 (Smilei official tst1d_17)
"""
from fractions import Fraction as F
import json
from pathlib import Path
import sys

import flint
from flint import acb, arb

flint.ctx.dps = 50


def arb_upper_fraction(x: arb, scale: int = 1 << 40) -> F:
    """Convert Arb ball x into an exact dyadic rational >= sup(x), verified by Arb ball inequality."""
    scaled_hi = (x * arb(scale)).upper()
    hi_int = int(scaled_hi.ceil().unique_fmpz())
    while not (arb(hi_int) / arb(scale) >= x):
        hi_int += 1
    assert arb(hi_int) / arb(scale) >= x
    return F(hi_int, scale)


def arb_from_frac(q: F) -> arb:
    return arb(q.numerator) / arb(q.denominator)


def build_gaussian_3d_caps(n_knots: int = 240, r_max: str = "8"):
    """Exact Arb outward bounds for f_0(x_hat, v) = (2*pi)^(-3/2) * exp(-|v|^2/2) on [0,1] x R^3."""
    pi = arb.pi()
    two = arb(2)
    c_norm = (two * pi) ** (arb(-3) / two)
    s2 = two.sqrt()
    s2pi = (two / pi).sqrt()
    r_step = arb_from_frac(F(r_max)) / arb(n_knots)
    caps = []
    for k in range(1, n_knots + 1):
        R = arb(k) * r_step
        e_term = (-(R * R) / two).exp()
        lvl = c_norm * e_term
        ex = (R / s2).erf() - s2pi * R * (arb(1) + R * R / arb(3)) * e_term
        if not (ex >= arb(0)):
            ex = ex.max(arb(0))
        caps.append({
            "level": str(arb_upper_fraction(lvl)),
            "excess_upper": str(arb_upper_fraction(ex)),
        })
    return {"total_mass": "1", "excess_caps": caps, "arb_dps": 50, "model": "4D_uniform_x_3D_gaussian"}


def build_mj_3d_caps(theta_num: int = 100, theta_den: int = 511, n_knots: int = 200, p_max: str = "5.5"):
    """Exact Arb outward bounds for 4D Maxwell-Juttner f_0(x_hat, p) = exp(-sqrt(1+p^2)/theta)/(4*pi*theta*K2(1/theta))."""
    pi = arb.pi()
    theta = arb(theta_num) / arb(theta_den)
    inv_t = arb(theta_den) / arb(theta_num)
    # In python-flint, arb.bessel_k(z, nu) takes argument FIRST, order SECOND!
    k2 = inv_t.bessel_k(arb(2))
    # Sanity check: for 1/theta = 5.11, K_2(5.11) is near 0.00419 (not K_5.11(2) ~ 10!)
    assert arb("0.0046") < k2 < arb("0.00475"), f"Unexpected K2({inv_t})={k2}"
    norm = theta * k2
    four_pi_norm = arb(4) * pi * norm
    caps = []
    M_cum = arb(0)
    p_prev = arb(0)
    p_step = arb_from_frac(F(p_max)) / arb(n_knots)
    for k in range(1, n_knots + 1):
        p = arb(k) * p_step
        # Rigorous Arb certified quadrature via acb.integral on [p_prev, p]
        dM = acb.integral(lambda q, analytic: (q * q) * (-(acb(1) + q * q).sqrt() * acb(inv_t)).exp(),
                          acb(p_prev), acb(p), rel_tol=1e-28, abs_tol=1e-30).real / norm
        M_cum = M_cum + dM
        p_prev = p
        lvl = (-(arb(1) + p * p).sqrt() * inv_t).exp() / four_pi_norm
        V = (arb(4) * pi / arb(3)) * (p ** 3)
        ex = M_cum - lvl * V
        if not (ex >= arb(0)):
            ex = ex.max(arb(0))
        caps.append({
            "level": str(arb_upper_fraction(lvl)),
            "excess_upper": str(arb_upper_fraction(ex)),
        })
    return {
        "total_mass": "1",
        "excess_caps": caps,
        "arb_dps": 50,
        "model": f"4D_uniform_x_3D_maxwell_juttner_theta_{theta_num}_{theta_den}",
        "K2_inv_theta_str": str(k2),
    }


if __name__ == "__main__":
    out_path = Path(sys.argv[1])
    data = {
        "gaussian_4d": build_gaussian_3d_caps(),
        "mj_100_511_4d": build_mj_3d_caps(100, 511),
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(data, indent=2) + "\n")
    print(f"Wrote Arb-certified rational excess_caps to {out_path} "
          f"(gauss={len(data['gaussian_4d']['excess_caps'])}, mj={len(data['mj_100_511_4d']['excess_caps'])})")
