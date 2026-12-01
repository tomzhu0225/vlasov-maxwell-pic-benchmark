#!/usr/bin/env python3
"""Regenerate all five main figures (figures/out/*.pdf) and Excel source-data workbooks."""
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS = [
    "make_fig1_trust_boundary.py",
    "make_fig2_exterior_diagnostics.py",
    "make_fig3_phase_occupancy.py",
    "make_fig4_strong_plasma.py",
    "make_fig5_theorem_ledger.py",
    "update_source_workbooks.py",
]


def main() -> None:
    for name in SCRIPTS:
        print(f"=== Running {name} ===", flush=True)
        subprocess.run([sys.executable, "-B", str(HERE / name)], check=True)
    print("All figures and source-data workbooks regenerated cleanly.")


if __name__ == "__main__":
    main()
