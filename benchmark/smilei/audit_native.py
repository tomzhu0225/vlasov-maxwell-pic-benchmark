"""Independently compare recorded initial Yee samples to the supplied data and check native scalars."""
import argparse
import json
from pathlib import Path
import h5py
import numpy as np
from compatible import pulse_difference
from physical import BUNIT, JUNIT, pulse_b
from verify_commission import scalars
from yee_initial import grid_name


def audit(run, grids):
    cfg = json.loads((run / "input.json").read_text())
    h, half = cfg["h"], cfg["L"]
    grid = grids / grid_name(half, h)
    guard = json.loads((grid / "grid.json").read_text())["guard"]
    start = round((half - 80) / h)
    scale = cfg["number"] / 2e11
    pair = cfg.get("pair", False)
    method = cfg.get("pulse_sampling", "point")
    correction = pulse_difference(method, h, half) if method != "point" else None
    values = {}
    with h5py.File(run / "Fields0.h5") as fields:
        initial = fields["data"]["0000000000"]
        for name in ["Ex", "Ey", "Ez", "Bx_m", "By_m", "Bz_m"]:
            i = "xyz".index(name[1])
            electric = name[0] == "E"
            measured = initial[name]
            centered = [axis == i if electric else axis != i for axis in range(3)]
            source = np.load(grid / (name[:2] + ".npy"), mmap_mode="r")
            size = measured.shape[0]
            if measured.shape != (round(160/h) + 1,) * 3:
                raise ValueError(f"Unexpected shape {measured.shape} for {name}")
            coords = [(start + np.arange(size) - .5 * d) * h - half for d in centered]
            sides = slice(guard + start, guard + start + size)
            maximum = interior = 0.
            usable = True
            for lo in range(0, size, 8):
                hi = min(lo + 8, size)
                region = slice(guard + start + lo, guard + start + hi)
                target = np.array(source[region, sides, sides]) * scale
                if pair and electric:
                    target.fill(0.)
                if not electric and cfg["tesla"]:
                    xx = np.stack(np.meshgrid(coords[0][lo:hi], coords[1], coords[2],
                                              indexing="ij"), axis=-1)
                    target += pulse_b(xx, cfg["tesla"], cfg.get("tilt", 0.))[..., i]
                    if correction is not None:
                        target += cfg["tesla"] * correction(i, *(xx[..., j] for j in range(3)))
                residual = np.abs(BUNIT * measured[lo:hi] - target)
                usable &= bool(np.isfinite(residual).all())
                maximum = max(maximum, float(np.max(residual)))
                inside = residual[max(0,1-lo):min(hi,size-1)-lo, 1:-1, 1:-1]
                if inside.size:
                    interior = max(interior, float(np.max(inside)))
            values[name] = {"finite": usable, "all_max_T": maximum, "interior_max_T": interior}
    series = scalars(run / "scalars.txt")
    indices = [i for a in series.values() for i in np.flatnonzero(~np.isfinite(a))[:1]]
    bad = min(indices) if indices else None
    result = dict(case=run.name, fields=values, scalar_count=len(series["time"]),
                  first_nonfinite_scalar_index=None if bad is None else int(bad),
                  boundary_distance_omitted_cells_for_interior=1,
                  global_field_initial_J=float(series["Uelm"][0] * JUNIT),
                  global_field_peak_J=float(np.nanmax(series["Uelm"]) * JUNIT)
                  if np.all(np.isfinite(series["Uelm"])) else None)
    return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work", type=Path)
    ap.add_argument("case")
    args = ap.parse_args()
    print(json.dumps(audit(args.work / "runs" / args.case, args.work / "build/grids"), indent=2,
                     allow_nan=False))
