#!/usr/bin/env python3
"""Verify WarpX baseline box-energy pass counts (0.5% and 0.1%) from archived summary."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SUMMARY = ROOT / "benchmark/results/reproduction/warpx/summary.json"


def main() -> None:
    data = json.loads(SUMMARY.read_text())
    rows = data["energy"]
    n_total = len(rows)
    n_05 = sum(r["maximum_relative"] < 0.005 for r in rows)
    n_01 = sum(r["maximum_relative"] < 0.001 for r in rows)
    print(f"WarpX baseline runs: {n_total} total, {n_05}/{n_total} < 0.5%, {n_01}/{n_total} < 0.1%")
    for r in sorted(rows, key=lambda x: x["maximum_relative"]):
        print(f"  {r['case']}: {100 * r['maximum_relative']:.4f}%")
    assert n_total == 12 and n_05 == 12 and n_01 == 9


if __name__ == "__main__":
    main()
