# Vlasov–Maxwell plasma solver benchmark (v2.0.1)

Companion software, Lean 4 formal proofs, archived campaign outputs, and figure-reproduction scripts for *Reusing formal Vlasov–Maxwell proofs to audit plasma simulations*.

## Repository layout

| Directory | Contents |
| --- | --- |
| `lean/` | Self-contained Lean 4.34.1 Lake project (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `build_all.py`) with all 16 downstream oracle and `Certified*` modules plus the 54-module Apache-2.0 upstream `OAI/Analysis/VlasovMaxwell` subset |
| `benchmark/` | Exterior continuum predictor (`reference/predict.py`), protocol, upstream licenses, and archived WarpX/Smilei exterior results |
| `phase-space-audit/` | Collisionless phase-volume occupancy scorer, 1D1V/6D marker-floor library (`cloud_bounds.py`), and offline replay (`verify.py`) |
| `campaigns/eulerian/` | 1D1V conservative Strang-split Eulerian remap (`run_eulerian_4mesh.py`, `exp1_beam_plasma_1d.py`) and archived 3-mesh JSON |
| `campaigns/merging/` | Smilei 2D Maxwell–Jüttner Weibel, WarpX 1D2V thinning, verbatim Smilei v5.1 `tst1d_17` merging deck, and outward Arb capacity scripts |
| `campaigns/nonlinear-3d/` | Arbitrary-precision Arb (`python-flint`) enclosures and Smilei 3D laser–plasma and pulse-free pair campaigns (`pilot4_verify.py`, `verify_flint.py`) |
| `campaigns/divcleaner/` | WarpX `ProjectionDivCleaner` PEC/PMC audit (`run_pec_compat_patched.py`), equal-marker control runner, and WarpX baseline threshold check (`check_warpx_energy_thresholds.py`) |
| `campaigns/provenance/` | Deduplicated 951-receipt Simjecture provenance summary and 10-catch SHA-256 ledger (`result4_catches.json`) |
| `figures/` | Scripts reproducing main Figs. 1–5 (`reproduce_all.py`) and Excel source-data workbooks (`figures/source-data/Figure-1..5-source-data.xlsx`) |

## Quick start

1. **Reproduce all five main figures and source-data Excel workbooks** (Python 3.11+, `numpy`, `scipy`, `matplotlib`):
   ```sh
   python3 -B figures/reproduce_all.py
   ```
2. **Run fast offline verification checks**:
   ```sh
   python3 -B benchmark/reference/predict.py --number 200000000000 --tesla 0.05 --hot-fraction 0.4 --light-mm 48
   python3 -B campaigns/divcleaner/check_warpx_energy_thresholds.py
   python3 -B campaigns/eulerian/run_eulerian_4mesh.py --check --fast
   python3 -B campaigns/nonlinear-3d/pilot4_verify.py
   ```
3. **Compile all Lean 4.34.1 oracle proofs from source**:
   ```sh
   cd lean
   lake exe cache get
   lake build
   ```
   For offline compilation against prebuilt Mathlib and `OAI` `.olean` trees, see `lean/README.txt` and `lean/build_all.py`.

See [REPRODUCE.txt](REPRODUCE.txt) for full replay details, [VERSIONS.md](VERSIONS.md) for pinned upstream revisions, [LICENSE](LICENSE) for license notices, and [CITATION.cff](CITATION.cff) for citation metadata.
