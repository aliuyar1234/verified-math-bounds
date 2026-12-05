# R4 numerical discovery

The proof checker in the parent directory is independent of every program and candidate menu here. These discovery tools use NumPy, SciPy, HiGHS and earlier track search helpers. Run the commands from the track directory. Each generated file stays under the R4 discovery directory.

## Reconstruct the certificate

The profiles in `latest.json` and `joint_kl.json` carry the rational source coefficients. The matching support files carry candidate row names. Numerical optimization chooses a support and rational Gaussian elimination recovers the weights. Different HiGHS versions can choose different optimal bases.

    python3 -B r4_discovery/export.py --profile r4_discovery/latest.json --support r4_discovery/latest_support.json --output r4_discovery/bootstrap.rebuilt.json
    python3 -B r4_discovery/export.py --post --input r4_discovery/bootstrap.rebuilt.json --output r4_discovery/transfer.rebuilt.json --menu r4_discovery/polar_outer.json r4_discovery/polar_kl.json r4_discovery/typed_gen.json r4_discovery/sym_polar.json r4_discovery/mirror.json r4_discovery/six_two.json r4_discovery/two_polar.json r4_discovery/separated_outer.json r4_discovery/fibring_outer.json
    python3 -B r4_discovery/finish.py --input r4_discovery/transfer.rebuilt.json --profile r4_discovery/joint_kl.json --support r4_discovery/joint_kl_support.json --general 4.69 --output r4_discovery/final.rebuilt.json --menu r4_discovery/latest_support.json r4_discovery/kl_improved_support.json r4_discovery/separated_outer.json r4_discovery/fibring_outer.json r4_discovery/separated_kl.json r4_discovery/fibring_kl.json --steps 18
    python3 -B r4_discovery/pack.py r4_discovery/final.rebuilt.json r4_discovery/weights.rebuilt.json
    python3 -IBS r4_cert.py --data r4_discovery/weights.rebuilt.json

The packer verifies every numerator divided by the shared denominator against the original rational multiplier. Both encodings are accepted by the standalone checker.

## What was searched

- With the R3 curve and diagonal input held fixed, the weighted-code run gave an outer objective of 4.477682. Adding the active-pair experiments and entropy cuts produced 4.467268. These numbers round up numerical LP outputs.
- The four-channel search substituted posterior sums and conditioned inputs into four-input diagrams. It generated two levels of observations and then expanded them to binary row spaces. It also compared reflected and dual diagrams. Coupled optimization of the common outer and cyclic bounds used the active geometries across all 82 directions.
- The cyclic search tested independent label flips after product symmetrization. Its proof and the conditions for transferring it to a KL product reference are in the main document.
- The reference-specific search generated polar rows directly for the entropic objectives. The two-law search enumerated the six-position lattice with alternating input types, then added ordinary, projected and intermediate-reference comparisons.
- The weighted Fano-plane generator enumerated all **60,194** inequivalent positive seven-type multiplicities with total size at most 36. It verified the count independently using Burnside's formula. The LP tested targeted configurations and an evenly spaced additional sample of 32 of these orbits, with duals. To generate another consecutive batch, use the commands below.
- The rank-four search used rectangular and cube incidence patterns and their dual intervals. The mixture search tested analytic two-component vertices and finite multicomponent candidates. A missing row from a positive support supplies no lower bound for a larger program.

    python3 -B r4_discovery/weighted3.py --maximum 36
    python3 -B r4_discovery/weighted3.py --maximum 36 --batch 0 --batch-size 48 --output fano_batch_0.json

The extra tangent directions in `tangent_seed.json` are discovery candidates. The released common bootstrap contracts all 82 directions in `latest.json`. The separate KL bootstrap contracts all 82 directions in `joint_kl.json`. The final comparison priced the same input cap twice, with uniform-set positivity available on the second solve. Both rational witnesses produce the same coefficient.
