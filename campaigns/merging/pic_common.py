#!/usr/bin/env python3
"""Shared runners/readers for the Wave 2 WarpX 26.11 + Smilei v5.1 Eq. 3 campaigns.
Rule 4: every subprocess uses blocking communicate() + threading.Timer watchdog (no timeout=)."""
from __future__ import annotations
import hashlib, math, os, subprocess, threading, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
RUNS = HERE / "runs"
WARPX_1D = Path(os.environ.get("WARPX_1D_BIN", "warpx.1d"))
SMILEI = Path(os.environ.get("SMILEI_BIN", "smilei"))
SMILEI_PY = os.environ.get("SMILEI_PY", "")


def sha256(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run_watchdog(cmd: list[str], cwd: Path, env: dict, max_sec: int = 900) -> tuple[float, str, str]:
    t0 = time.perf_counter()
    proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, text=True)
    fired = []
    timer = threading.Timer(max_sec, lambda: (fired.append(1), proc.kill()))
    timer.start()
    try:
        out, err = proc.communicate()
    finally:
        timer.cancel()
    wall = time.perf_counter() - t0
    if fired:
        raise RuntimeError(f"watchdog fired after {max_sec}s: {cmd} in {cwd}")
    if proc.returncode != 0:
        raise RuntimeError(f"{cmd} rc={proc.returncode} in {cwd}\n{out[-2000:]}\n{err[-2000:]}")
    return wall, out, err


def smilei_env(threads: int = 4) -> dict:
    env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
    env.update(PYTHONNOUSERSITE="1", PYTHONPATH=SMILEI_PY, OMP_NUM_THREADS=str(threads))
    return env


def smilei_scalars(d: Path) -> dict[str, np.ndarray]:
    cidx = {}
    for line in (d / "scalars.txt").read_text().splitlines():
        parts = line.split()
        if line.startswith("# ") and len(parts) >= 3 and parts[1].isdigit():
            cidx[parts[2]] = int(parts[1]) - 1
    arr = np.loadtxt(d / "scalars.txt")
    return {k: arr[:, i] for k, i in cidx.items()}


def rel_l2(a: np.ndarray, ref: np.ndarray) -> float:
    return float(np.linalg.norm(a - ref) / np.linalg.norm(ref))


def bin_keys(cols: list[np.ndarray], widths: list[float], periods: list[float | None]) -> np.ndarray:
    """Pack per-axis integer bin indices (floor(x/width), periodic axes wrapped) into int64 keys."""
    key = np.zeros(len(cols[0]), dtype=np.int64)
    for c, w, per in zip(cols, widths, periods):
        x = np.mod(c, per) if per is not None else c
        idx = np.floor(x / w).astype(np.int64) + 512
        if np.any(idx < 0) or np.any(idx >= 1024):
            raise ValueError("bin index outside 10-bit packing range")
        key = (key << 10) | idx
    return key


def summarize_energy(t: np.ndarray, etot: np.ndarray) -> float:
    """Max-over-time relative total-energy drift |E(t)-E(0)|/E(0)."""
    return float(np.max(np.abs(etot - etot[0])) / abs(etot[0]))
