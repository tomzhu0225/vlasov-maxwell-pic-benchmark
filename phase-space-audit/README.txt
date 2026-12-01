Collisionless bounds on phase-space readouts
Supplementary software for Reusing formal Vlasov–Maxwell proofs to certify plasma solver outputs
22 November 2026

Run from this directory with Python 3.12, NumPy and SciPy:

    python3 -B verify.py

The replay regenerates twelve conservative Eulerian runs, scores every longitudinal
and six-dimensional readout, and checks the claimed count thresholds. Native
simulation measurements contain the lossless integer counts on the 64-by-128
longitudinal bins, and for the compact clouds the multiplicity of every occupied-bin
count. These are sufficient to recover every sorted prefix. All decisions use a
0.005 allowance in units of the initial number of electrons. Passing means that
the readout is consistent with this one-sided constraint. It gives no upper
bound on trajectory error. The exact physical inputs and the distinction between
continuous and discrete claims are in Supplementary Note 4.

    measurements/native.json       16 one-dimensional Smilei run and raw file digests
    measurements/smilei.npz        native count arrays, field peaks and energy readouts
    measurements/snapshots.csv     156 Eulerian and 416 longitudinal Smilei snapshots/readouts
    measurements/clouds.json       eight 3D Smilei run digests, bin multiplicities and scalars
    measurements/clouds.csv        120 six-dimensional scores
    measurements/collocated.csv    120 checks after synchronizing positions with momenta
    measurements/replay.json       fresh native repeats and independent readout comparisons
    measurements/lean.json         checked source, imported object digests and theorem axioms

Each row of snapshots.csv or clouds.csv is one diagnostic for one output time.
The 3D maximum is enclosed by rational calculations. The CSV rounds the two
endpoints to nearest binary64 for display; cloud_bounds.py re-evaluates the
rational decision. The protocols specify the inputs, scrambles, binning and
score. The Eulerian runs are exploratory. The longitudinal PIC suite was fixed
after Eulerian development, and the 3D suite after the longitudinal comparisons.

Use the reference with other readouts

    python3 -B score_histogram.py example-reference.json example-readout.csv

The CSV gives a unique bin id, its phase volume, and a lower bound on its
reported particle mass. Volumes may differ. Bins must be disjoint and all
units and species must agree. The JSON supplies the total mass and rigorous
upper bounds on initial excess mass at specified density levels. The example
uses one threshold and two aggregates from the 606-cell Eulerian witness,
rounded downward. It certifies a mass discrepancy of at least 0.8652%.

Alternatively give a list density_caps of {volume,density_upper} for disjoint
initial cells and a tail_mass_upper for the region outside them. The scorer
integrates the upper envelope, tests each distinct density breakpoint, and
returns the selected readout bin ids, their combined volume, continuum cap
and excess. A cell-average initial density alone cannot supply a pointwise
upper bound in that cell. An optional initial_positive_error adds an upper bound
on the positive mass difference between actual and nominal initial densities.
Setting it to "0.003" in the example leaves a certified discrepancy of 0.5652%.
Use integer, decimal or "a/b" values in consistent
units. The general scorer requires only Python's standard library.

Native replay (also requires h5py and a Smilei 5.1 executable built with Python):

    python3 native.py --smilei /path/to/smilei --work /new/run1 --output /new/readouts1
    python3 native3d.py --smilei /path/to/smilei --work /new/run3 --output /new/clouds.json

The decks use a single MPI rank, one OpenMP thread for 1D and two for 3D.
SMILEI_PYTHONPATH may specify the NumPy site-packages directory compatible with
the embedded Python. Use fresh output paths. Smilei is pinned to revision
438d43d8ab727d02dd8f4402c50393343e871b99. The public v1 benchmark provides
the original build recipe. The execution files were collected on this host;
their file hashes identify these measurements irrespective of other hosts'
HDF5 layouts, timing logs or ordering of tracked particles.

To rescore a replay, place its native.json, smilei.npz and clouds.json in one
directory and use analyze.py --measurements DIR --write NEW.csv and
cloud_bounds.py --measurements DIR --write NEW3.csv. To compare fresh raw HDF5
directly with the delivered compact data and repeat the leapfrog staggering
control, run check_native.py --longitudinal /new/run1 --clouds /new/run3.
Add --original-hashes when verifying the original measured raw files.

Formal replay uses the original release's OpenAI object tree and Mathlib:

    python3 check_proof.py --lean /path/to/lean --upstream-build /path/to/upstream/build --mathlib /path/to/mathlib

Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, and the OpenAI
sources at 4eaee87548250b2682affda7d05d947c05554bae match the original release
(https://github.com/tomzhu0225/vlasov-maxwell-pic-benchmark/releases/tag/v1.0.0).
The files WithinFlow.lean and RetardedPhaseDomain.lean provide the imported phase
change of variables and characteristic transport. The new Lean module checks
the all-space 3D implication and the count argument. The periodic 1D reduction
and the ellipsoidal change of variables are described analytically in Note 4.
stream_profile and cloud_profile check both radial polynomial primitives in Lean.
The rational cap arithmetic runs separately from the native simulation.

To rebuild Figure 3 and the source workbook from the unpacked software, run
python3 ../scripts/make_occupancy_figure.py (also requires Matplotlib).
The proof, computational scripts and compact readouts are included here. The
original WarpX and Smilei exterior-field studies remain in the v1 release.
