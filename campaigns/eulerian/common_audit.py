"""Shared Smilei runner (watchdog-safe) and exact/outward rational Eq. 3 scorers."""
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import threading
import time
import numpy as np

PAPER_ROOT = Path(__file__).resolve().parents[2]
SMILEI_BIN = Path(os.environ.get("SMILEI_BIN", "smilei"))
SMILEI_PY = os.environ.get("SMILEI_PY", "")
SMILEI_SHA256_EXPECTED = "6e7fab7f3e9f1dc8fd649e6130c4f1f20c6019616f20d4134e047eb4288ebf66"

sys.path.insert(0, str(PAPER_ROOT / "phase-space-audit"))
from cloud_bounds import PI_LO, PI_HI, capacity as cloud_cap, marker_floor as cloud_marker_floor
from score_histogram import score as score_general_histogram


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run_smilei(deck: Path, cwd: Path, omp_threads: int = 1, watchdog_sec: float = 300.0) -> float:
    """Run Smilei with blocking proc.wait() + Timer watchdog (no CPython timeout= polling)."""
    env = os.environ | {
        "OMP_NUM_THREADS": str(omp_threads),
        "OPENBLAS_NUM_THREADS": "1",
        "PYTHONNOUSERSITE": "1",
        "PYTHONPATH": SMILEI_PY,
    }
    log_path = cwd / "run.log"
    t0 = time.perf_counter()
    with log_path.open("w") as log_f:
        proc = subprocess.Popen([str(SMILEI_BIN), str(deck)], cwd=cwd, env=env,
                                stdout=log_f, stderr=subprocess.STDOUT)
        timed_out = False
        def _kill():
            nonlocal timed_out
            timed_out = True
            proc.kill()
        timer = threading.Timer(watchdog_sec, _kill)
        timer.start()
        try:
            rc = proc.wait()
        finally:
            timer.cancel()
    wall = time.perf_counter() - t0
    if timed_out or rc != 0 or "\n END\n" not in log_path.read_text():
        raise RuntimeError(f"Smilei failed in {cwd} (rc={rc}, timed_out={timed_out})")
    return wall


def parse_scalars(path: Path):
    lines = path.read_text().splitlines()
    cols = [l for l in lines if l.startswith("#")][-1].split()[1:]
    arr = np.loadtxt(path)
    return {c: arr[:, i] for i, c in enumerate(cols)}


def score_stream_exact(values: np.ndarray, mass_scale: F, cell_area: F, supp_area: F, tol: F = F(1, 200)):
    """Exact integer-arithmetic Eq. 3 score using PlasmaOccupancy.stream_profile."""
    ordered = np.sort(values.ravel())[::-1]
    if values.dtype.kind in "iu":
        entries = [int(v) for v in ordered if v > 0]
        denom = 1
    else:
        ratios = [float(v).as_integer_ratio() for v in ordered if v > 0]
        denom = max((q for _, q in ratios), default=1)
        entries = [p * (denom // q) for p, q in ratios]
    ratio = cell_area / supp_area
    rn, rd = ratio.numerator, ratio.denominator
    # Common integer denominator for mass - C(s): 16 * rd^7 * denom * mass_scale.denominator
    rd2 = rd * rd; rd4 = rd2 * rd2; rd6 = rd4 * rd2; cap_den = 16 * rd6 * rd
    mass_den = denom * mass_scale.denominator
    mass_fac = mass_scale.numerator * cap_den
    total = 0; best_num = 0; best_k = 0; best_tot = 0
    for k, val in enumerate(entries, 1):
        total += val
        a = k * rn
        if a >= rd:
            cap_num = cap_den
        else:
            a2 = a * a
            cap_num = a * (35 * rd6 + a2 * (-35 * rd4 + a2 * (21 * rd2 - 5 * a2)))
        gap_num = total * mass_fac - cap_num * mass_den
        if gap_num > best_num:
            best_num, best_k, best_tot = gap_num, k, total
    best_gap = F(best_num, cap_den * mass_den)
    best_mass = F(best_tot, denom) * mass_scale
    s = min(F(1), F(best_k * rn, rd))
    best_cap = s * (35 + s * s * (-35 + s * s * (21 - 5 * s * s))) / 16
    assert best_mass - best_cap == best_gap, "Integer scan mismatch"
    return dict(k=best_k, measured=float(best_mass), upper=float(best_cap),
                excess=float(best_gap), excess_frac=str(best_gap),
                flagged=int(best_gap > tol))


@lru_cache(maxsize=None)
def weibel_3d_cap_bounds(k: int, vol_ratio_num: int, vol_ratio_den: int):
    """Outward rational enclosure [lo, hi] for C_3D(k*v) = 1 - (1 - u)^4, u = min(1, k*v/(pi*L*wx*wy))."""
    q = F(k * vol_ratio_num, vol_ratio_den)
    u_lo = min(F(1), q / PI_HI)
    u_hi = min(F(1), q / PI_LO)
    return F(1) - (F(1) - u_lo)**4, F(1) - (F(1) - u_hi)**4


def weibel_marker_floor(vol_ratio_num: int, vol_ratio_den: int, tol: F = F(1, 200)) -> int:
    """Exact minimum equal-weight markers N satisfying C_3D(N*v) >= 1 - tol (marker_floor_sharp)."""
    lo, hi = 0, int(4 * vol_ratio_den // vol_ratio_num) + 10
    while weibel_3d_cap_bounds(hi, vol_ratio_num, vol_ratio_den)[0] < F(1) - tol:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        c_lo, c_hi = weibel_3d_cap_bounds(mid, vol_ratio_num, vol_ratio_den)
        if c_hi < F(1) - tol:
            lo = mid
        elif c_lo >= F(1) - tol:
            hi = mid
        else:
            raise ArithmeticError("Refine pi bracket")
    assert weibel_3d_cap_bounds(lo, vol_ratio_num, vol_ratio_den)[1] < F(1) - tol <= weibel_3d_cap_bounds(hi, vol_ratio_num, vol_ratio_den)[0]
    return hi


def score_weibel_3d_outward(weights_by_bin: np.ndarray, total_weight: float,
                            vol_ratio_num: int, vol_ratio_den: int, tol: F = F(1, 200)):
    """Outward rational Eq. 3 score on 3D (x, px, py) weighted histogram for Weibel."""
    w_sorted = np.sort(weights_by_bin[weights_by_bin > 0])[::-1]
    ratios = [float(v).as_integer_ratio() for v in w_sorted]
    tw = F(*float(total_weight).as_integer_ratio())
    # Check if uniform integer counts for fast exact arithmetic
    cum = F(0)
    best_lo = F(0); best_hi = F(0); best_k = 0; best_mass = F(0)
    for k, (p, q) in enumerate(ratios, 1):
        cum += F(p, q)
        m = cum / tw
        c_lo, c_hi = weibel_3d_cap_bounds(k, vol_ratio_num, vol_ratio_den)
        g_lo = m - c_hi
        g_hi = m - c_lo
        if g_lo > best_lo:
            best_lo, best_k, best_mass = g_lo, k, m
        if g_hi > best_hi:
            best_hi = g_hi
    if best_hi - best_lo > F(1, 10**12) or (best_lo <= tol < best_hi):
        raise ArithmeticError("Ambiguous 3D Weibel outward enclosure")
    return dict(k=best_k, measured=float(best_mass), excess_lo=float(best_lo),
                excess_hi=float(best_hi), flagged=int(best_lo > tol))
