"""Determine which requested observation cones are disjoint from the possible source."""
import argparse
from fractions import Fraction
import json
from pathlib import Path


def rational(x):
    if isinstance(x, bool):
        raise ValueError("Expected a finite distance in millimetres")
    try:
        return Fraction(str(x))
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("Expected a finite distance in millimetres") from exc


def triple(v):
    if not isinstance(v, (list, tuple)) or len(v) != 3:
        raise ValueError("A Cartesian coordinate must have three entries")
    return tuple(map(rational, v))


def regions(cfg):
    if "source_regions" in cfg:
        if "source_center_mm" in cfg or "source_radius_mm" in cfg:
            raise ValueError("Specify either source_regions or one source centre and radius")
        items = cfg["source_regions"]
    else:
        items = [{"type": "ball", "center_mm": cfg["source_center_mm"], "radius_mm": cfg["source_radius_mm"]}]
    if not isinstance(items, list):
        raise ValueError("source_regions must be a list of bounding regions")
    result = []
    for region in items:
        if region["type"] == "ball":
            center, radius = triple(region["center_mm"]), rational(region["radius_mm"])
            if radius < 0:
                raise ValueError("Source radius must be nonnegative")
            result.append(("ball", center, radius))
        elif region["type"] == "box":
            lo, hi = triple(region["min_mm"]), triple(region["max_mm"])
            if any(a > b for a, b in zip(lo, hi)):
                raise ValueError("Invalid bounds of a source box")
            result.append(("box", lo, hi))
        else:
            raise ValueError("Source bounds must be a ball or an axis-aligned box")
    return result


def sampled_windows(cfg):
    bounds = regions(cfg)
    center, half = triple(cfg["observation_center_mm"]), rational(cfg["observation_halfwidth_mm"])
    if half <= 0:
        raise ValueError("Observation half-width must be positive")
    points = [triple(point) for point in cfg["probes_mm"]]
    times = list(map(rational, cfg["light_mm"]))
    if not times or any(s < 0 for s in times):
        raise ValueError("Light-travel times must be nonnegative and nonempty")
    face_gaps = []
    probe_gaps = [[] for _ in points]
    for shape, first, second in bounds:
        if shape == "ball":
            face_gaps.append(min(half - abs(a-b) - second for a, b in zip(center, first)))
            for point, gaps in zip(points, probe_gaps):
                gaps.append((sum((a-b)**2 for a, b in zip(point, first)), second))
        else:
            face_gaps.append(min(min(a-(m-half), (m+half)-b) for a, b, m in zip(first, second, center)))
            for point, gaps in zip(points, probe_gaps):
                gaps.append((sum(max(a-x, x-b, 0)**2 for a, b, x in zip(first, second, point)), 0))
    return [{"light_mm": float(s), "energy": all(gap > s for gap in face_gaps),
             "probes": [all(d2 > (s+radius)**2 for d2, radius in gaps) for gaps in probe_gaps]}
            for s in times]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("geometry", type=Path)
    args = parser.parse_args()
    config = json.loads(args.geometry.read_text(), parse_float=str)
    print(json.dumps(sampled_windows(config), indent=2))
