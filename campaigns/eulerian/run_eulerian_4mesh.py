#!/usr/bin/env python3
"""Reproduce research/option-a-prep/eulerian_refinement_4mesh.json (Fig. 3a).

Runs the 1D1V relativistic beam-plasma conservative Strang-split remap with
Superbee and MC slope limiters across 32x80, 64x160, 128x320, and 256x640
meshes, scoring equation (3) excess with exact rational Fraction arithmetic.
"""
import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from common_audit import score_stream_exact  # noqa: E402
from exp1_beam_plasma_1d import L_BOX, N_BEAM, PMAX, PMIN, TIMES, W_BEAM, run_eulerian  # noqa: E402

MESHES = [
    (32, 80, 0.125),
    (64, 160, 0.0625),
    (128, 320, 0.03125),
    (256, 640, 0.015625),
]


def run_all(include_fine: bool = True) -> dict:
    out = {}
    grid_list = MESHES if include_fine else MESHES[:3]
    for nx, np_, dt in grid_list:
        for lim in ("superbee", "mc"):
            exact_all = nx <= 128
            snaps, wall = run_eulerian(nx, np_, dt, lim, exact_score=exact_all)
            peak_t = max(TIMES, key=lambda t: snaps[t]["excess"])
            s = snaps[peak_t]
            u0 = snaps[0]["utot"]
            edrift = max(abs(snaps[t]["utot"] - u0) / u0 for t in TIMES)
            rec = {
                "mesh": f"{nx}x{np_}",
                "limiter": lim,
                "dt": dt,
                "wall_s": round(wall, 3),
                "peak_t": peak_t,
                "eq3_excess": s["excess"],
                "edrift": edrift,
                "mass_err": max(snaps[t]["mass_err"] for t in TIMES),
                "min_f": min(snaps[t]["min_f"] for t in TIMES),
                "max_f_ratio": max(snaps[t]["max_f_ratio"] for t in TIMES),
            }
            if not exact_all:
                cell_area = (L_BOX / nx) * ((PMAX - PMIN) / np_)
                supp_area = 2 * W_BEAM * L_BOX
                mass_scale = cell_area / (N_BEAM * L_BOX)
                sc = score_stream_exact(s["fb"], mass_scale, cell_area, supp_area)
                rec["eq3_excess_exact"] = sc["excess"]
                rec["eq3_k"] = sc["k"]
            print(
                f"{lim:8s} {nx:3d}x{np_:3d} ({wall:5.2f}s): peak_t={peak_t:2d}, "
                f"excess={100 * rec.get('eq3_excess_exact', rec['eq3_excess']):.4f}%, "
                f"edrift={100 * edrift:.4f}%, max_f/f0={rec['max_f_ratio']:.4f}",
                flush=True,
            )
            out[f"{lim}_{nx}x{np_}"] = rec
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=HERE / "eulerian_refinement_4mesh.json")
    ap.add_argument("--check", action="store_true", help="Compare results against existing JSON without overwriting")
    ap.add_argument("--fast", action="store_true", help="Skip 256x640 fine mesh (~5s instead of ~105s)")
    args = ap.parse_args()
    res = run_all(include_fine=not args.fast)
    if args.check:
        ref = json.loads(args.out.read_text())
        for k, v in res.items():
            for fld in ("peak_t", "eq3_excess", "edrift", "max_f_ratio"):
                if fld == "peak_t" and v["eq3_excess"] < 1e-12 and ref[k]["eq3_excess"] < 1e-12:
                    continue
                assert abs(v[fld] - ref[k][fld]) < 1e-12, f"Mismatch {k}.{fld}: {v[fld]} vs {ref[k][fld]}"
        print("CHECK PASSED: exact match with archived eulerian_refinement_4mesh.json")
    else:
        args.out.write_text(json.dumps(res, indent=2) + "\n")
        print(f"Wrote {args.out}")


if __name__ == "__main__":
    main()
