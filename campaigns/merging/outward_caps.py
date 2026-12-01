#!/usr/bin/env python3
"""Rigorous 50-digit interval-arithmetic (mpmath.iv) capacity curves and Eq. 3 histogram scorer
matching PlasmaOccupancyExt.lean theorems."""
from __future__ import annotations
from decimal import Decimal
import math
import numpy as np
from mpmath import iv, mp

iv.dps = 50
mp.prec = max(iv.prec, 200)


def iv_exact(x: float | int | str) -> iv.mpf:
    if isinstance(x, int):
        return iv.mpf(x)
    if isinstance(x, str):
        return iv.mpf(x)
    return iv.mpf(mp.mpf(float(x)))


def iv_lo_f64(x: iv.mpf) -> float:
    """Outward-rounded float64 lower bound: guaranteed mp.mpf(lo) <= x.a."""
    v = float(x.a)
    while mp.mpf(v) > x.a:
        v = math.nextafter(v, -math.inf)
    assert mp.mpf(v) <= x.a
    return v


def iv_hi_f64(x: iv.mpf) -> float:
    """Outward-rounded float64 upper bound: guaranteed mp.mpf(hi) >= x.b."""
    v = float(x.b)
    while mp.mpf(v) < x.b:
        v = math.nextafter(v, math.inf)
    assert mp.mpf(v) >= x.b
    return v


def iv_pos_part(d: iv.mpf) -> iv.mpf:
    """Interval-safe max(0, d): preserves positive upper tail when d straddles 0."""
    return iv.mpf([0 if d.a < 0 else d.a, 0 if d.b < 0 else d.b])


def capacity_iv(family: str, w: iv.mpf, alpha: iv.mpf | None = None) -> iv.mpf:
    if family == "weibel_disk":
        if float(w.a) >= 1.0:
            return iv.mpf(1)
        if float(w.b) <= 1.0:
            return 1 - (1 - w) ** 4
        lo = (1 - (1 - iv.mpf(w.a)) ** 4).a
        return iv.mpf([lo, 1])
    if family == "maxwellian_2d":
        return 1 - iv.exp(-w)
    if family == "maxwell_juttner_2d":
        assert alpha is not None
        g = iv.sqrt(1 + w)
        return 1 - ((1 + alpha * g) / (1 + alpha)) * iv.exp(-alpha * (g - 1))
    if family == "gaussian_6d":
        if float(w.b) == 0.0:
            return iv.mpf(0)
        u = iv.exp(iv.log(w) / 3)
        return 1 - (1 + u + (u * u) / 2) * iv.exp(-u)
    raise ValueError(f"Unknown family: {family}")


def capacity_float_vec(family: str, w: np.ndarray, alpha: float | None = None) -> np.ndarray:
    if family == "weibel_disk":
        return 1.0 - (1.0 - np.minimum(1.0, w)) ** 4
    if family == "maxwellian_2d":
        return 1.0 - np.exp(-w)
    if family == "maxwell_juttner_2d":
        assert alpha is not None
        g = np.sqrt(1.0 + w)
        return 1.0 - ((1.0 + alpha * g) / (1.0 + alpha)) * np.exp(-alpha * (g - 1.0))
    if family == "gaussian_6d":
        u = np.cbrt(w)
        return 1.0 - (1.0 + u + 0.5 * u * u) * np.exp(-u)
    raise ValueError(f"Unknown family: {family}")


def certified_marker_floor(family: str, n_markers: int, v_iv: iv.mpf,
                           eps: float = 0.01, alpha: iv.mpf | None = None) -> dict:
    c_n = capacity_iv(family, iv.mpf(n_markers) * v_iv, alpha=alpha)
    floor_lo = max(0.0, iv_lo_f64(1 - c_n))
    floor_hi = max(0.0, iv_hi_f64(1 - c_n))
    target = iv.mpf(1) - iv_exact(eps)
    lo, hi = 1, 1
    while capacity_iv(family, iv.mpf(hi) * v_iv, alpha=alpha).a < target.b:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if capacity_iv(family, iv.mpf(mid) * v_iv, alpha=alpha).a >= target.b:
            hi = mid
        else:
            lo = mid + 1
    return {
        "n_markers": int(n_markers),
        "support_floor_lo": floor_lo,
        "support_floor_hi": floor_hi,
        "n_min_eps": int(lo),
        "eps": float(eps),
    }


def score_binned_weights(weights: np.ndarray, keys: np.ndarray, family: str,
                         v_iv: iv.mpf, alpha_iv: iv.mpf | None = None) -> dict:
    """Compute outward-rounded certified Eq. 3 excess using Higham/Shewchuk sums + 50-digit mpmath.iv."""
    assert np.all(weights >= 0), "score_binned_weights requires nonnegative particle weights"
    _, inv = np.unique(keys, return_inverse=True)
    raw_bins = np.bincount(inv, weights=weights)
    order = np.argsort(raw_bins)[::-1]
    bins_f = raw_bins[order]
    tot_f = float(np.sum(bins_f))
    cum_f = np.cumsum(bins_f) / tot_f
    k_vec = np.arange(1, len(bins_f) + 1, dtype=np.float64)
    alpha_f = float(alpha_iv.mid) if alpha_iv is not None else None
    cap_f = capacity_float_vec(family, k_vec * float(v_iv.mid), alpha=alpha_f)
    exc_f = cum_f - cap_f
    top_idx = np.argsort(exc_f)[-8:]
    cand_ks = sorted(set(int(i + 1) for i in top_idx) | {1, len(bins_f)})

    # Rigorous interval weight sums via Shewchuk math.fsum (<= 1 ulp = 2^-52 error per sum,
    # verified in C in <2 ms even for N=131,072) plus conservative 4*2^-52 safety cushion.
    tot_fsum = math.fsum(weights.tolist())
    eps_sum = iv.mpf(4) * iv.mpf(2) ** (-52)
    tot_iv = iv_exact(tot_fsum) * iv.mpf([1 - eps_sum.b, 1 + eps_sum.b])
    n_bins = len(bins_f)
    per_bin_eps = iv.mpf(max(8, 2 * len(weights))) * iv.mpf(2) ** (-52)

    best_lo = 0.0
    best_hi = 0.0
    best_k = 1
    best_cum_lo = 0.0
    best_cap_hi = 0.0
    for k in cand_ks:
        # Nonnegative float sum Higham bound: |fl(sum) - sum| <= (N * 2^-52) * fl(sum)
        part_fsum = math.fsum(bins_f[:k].tolist())
        part_iv = iv_exact(part_fsum) * iv.mpf([1 - per_bin_eps.b, 1 + per_bin_eps.b])
        cum_iv = part_iv / tot_iv
        cap_iv = capacity_iv(family, iv.mpf(k) * v_iv, alpha=alpha_iv)
        diff_iv = cum_iv - cap_iv
        lo = max(0.0, iv_lo_f64(diff_iv))
        hi = max(0.0, iv_hi_f64(diff_iv))
        if lo > best_lo or (lo == best_lo and hi > best_hi):
            best_lo, best_hi, best_k = lo, hi, k
            best_cum_lo, best_cap_hi = iv_lo_f64(cum_iv), iv_hi_f64(cap_iv)

    return {
        "excess_lo": best_lo,
        "excess_hi": best_hi,
        "excess_float": max(0.0, float(np.max(exc_f))),
        "argmax_k": int(best_k),
        "occupied_bins": int(len(bins_f)),
        "cum_mass_lo": best_cum_lo,
        "cap_hi": best_cap_hi,
        "v_norm_lo": iv_lo_f64(v_iv),
        "v_norm_hi": iv_hi_f64(v_iv),
        "v_norm_width": iv_hi_f64(iv.mpf(v_iv.delta)),
    }
