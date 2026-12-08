# Pinned Software Versions (v2.0.3)

All formal proofs, outward enclosures, and production-code audits in *Reusing formal Vlasov–Maxwell proofs to audit plasma simulations* were executed against the following pinned software revisions:

| Component | Version / Revision | Source |
| --- | --- | --- |
| Lean 4 | `leanprover/lean4:v4.34.1` | `lean/lean-toolchain` |
| Mathlib4 | `d13f23b723b8a846827a245b89c10fc7d3f11612` | `lean/lakefile.toml`, `lean/lake-manifest.json` |
| OpenAI `math` (Vlasov–Maxwell) | `4eaee87548250b2682affda7d05d947c05554bae` | 54-module Apache-2.0 subset in `lean/OAI/` |
| `python-flint` / FLINT Arb | `0.8.0` / FLINT `3.3.1` | Arbitrary-precision ball enclosures (`campaigns/nonlinear-3d/`, `campaigns/merging/`) |
| Smilei | `v5.1` (`438d43d8ab72`) | Exterior benchmark, 2D Weibel merging, 3D pulse-driven/pair suites, `tst1d_17` |
| WarpX (exterior baseline) | `cf55333015a4` | Semi-implicit exterior benchmark |
| WarpX (thinning & div-cleaner) | `26.07`, `26.11` (`93aa1ad4e`), `development` (`c906c30bf`) | 1D Weibel thinning and `ProjectionDivCleaner` audit |
| WarpX Pull Request #7586 | `50fbac964` | https://github.com/BLAST-WarpX/warpx/pull/7586 |
| Simjecture | `v0.7.1` | https://doi.org/10.5281/zenodo.24053106 |
