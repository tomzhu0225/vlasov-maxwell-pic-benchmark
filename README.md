# Vlasov–Maxwell plasma solver benchmark

This is the companion software for *Reusing formal Vlasov–Maxwell proofs to certify plasma solver outputs*. It tests the energy inside an observation box and the signed magnetic field at two probes in a three-dimensional plasma. Before signals from the particles reach those locations, the initial fields determine what a simulation should measure.

**[Download the complete benchmark, version 1.0.0](https://github.com/tomzhu0225/vlasov-maxwell-pic-benchmark/releases/download/v1.0.0/Supplementary-Software.zip)** (163 MiB). The [release page](https://github.com/tomzhu0225/vlasov-maxwell-pic-benchmark/releases/tag/v1.0.0) lists the archive and its SHA-256 checksum. GitHub's automatic “Source code” downloads contain the small example below. Use **Supplementary-Software.zip** for the full study.

### Predict a measurement

The `benchmark/reference/` directory in this repository contains the standalone predictor and the reference tables it reads. With Python 3.11 or later, run from the root of this checkout:

```sh
python3 -B -S benchmark/reference/predict.py --number 200000000000 --tesla 0.05 --hot-fraction 0.4 --light-mm 48
```

The output is one CSV row of energy and magnetic predictions with lower and upper bounds. Here `--light-mm 48` means the time for light to travel 48 mm (about 160.11 ps). It is a time coordinate, not the probe position. Omit it for the 49-point history. The [fixed protocol](benchmark/protocol.json) gives the physical setup.

### Reproduce the paper

Download **Supplementary-Software.zip**, extract it, and follow its README. The same [instructions are readable here](REPRODUCE.txt). The archive includes:

| Question | Where to start after extraction |
| --- | --- |
| Do the WarpX and Smilei fields and energy agree with the continuum predictions? Do two coarse runs recover the parameters? | Extract `Reproducible-benchmark.zip`; see `benchmark/README.txt` and run `verify.py --all` from that directory. |
| How many shared time profiles are needed at the stated accuracy? | `generalized-optimality/verify.py` and `observable-compression/replay_selection.py` use the supplied proof and numerical records. |
| How fast was the separate implicit WarpX prototype when both methods met the accuracy criteria? | `full-state-midpoint/audit_timings.py` replays the comparison from archived run logs. This timing used numerical reference grids. |

The archive checks run offline with the Python standard library. Building Lean proofs from source or rerunning the native simulations has additional dependencies documented in the archive. The `benchmark/licenses/` directory preserves upstream notices. See [CITATION.cff](CITATION.cff) for the benchmark citation; the Simjecture software used to track the work is cited separately in the paper.
