# Round 5 discovery and reproduction

The deliverable is the standalone certificate at the track root. The LP programs here use NumPy, SciPy, HiGHS and earlier discovery code to find nonnegative multipliers. The released verifier imports only the Python standard library. The source coefficient 16 is proved in Section 2 of the proof.

## Replaying the result

Run the following commands in the track root.

```sh
python3 -IBS r5_cert.py
python3 -IBS r5_cert.py --fractions
python3 -B r5_stress.py
```

The first command checks the signs, every coordinate of every rational identity, the source dependencies, and both bootstrap contractions. The second prints the four unrounded rational bounds. The third independently samples actual distributions and enumerates exact paired-flip mass tables.

## Reconstructing the discovery export

The common bootstrap uses 48 cyclic directions. The KL bootstrap uses 64, at trial 3.9999. The first 48 KL witnesses can be recovered once and reused unchanged after the final 16 directions are added. The following commands rebuild the release from its profiles and row menus. The installed HiGHS version can change which exact witnesses it recovers. The released weights replay independently of HiGHS.

```sh
d=r5_discovery
python3 -B "$d/boot_exact.py" --profile "$d/release5_profile.json" --support "$d/release5_support.json" --output "$d/rebuilt_boot.json"
python3 -B "$d/post.py" --input "$d/rebuilt_boot.json" --output "$d/rebuilt_transfer.json" --steps 10 --menu \
  "$d/entropic_support.json" "$d/orient_gen.json" "$d/release5_support.json" "$d/complete_gen.json" "$d/complete_symrec.json" "$d/complete_tworec.json" "$d/orient_symrec.json" "$d/orient_tworec.json" "$d/lattice_kl.json" "$d/star_kl.json" "$d/mapstar_menu.json"
python3 -B "$d/kl_branches.py" --profile "$d/fixedfour_profile.json" --support "$d/fixedfour_support.json" --general 4.532 --output "$d/rebuilt_branches.json"
python3 -B "$d/kl_exact.py" --input "$d/rebuilt_transfer.json" --cached "$d/rebuilt_branches.json" --profile "$d/extra4_profile.json" --support "$d/extra4_support.json" --general 4.532 --steps 28 --output "$d/rebuilt_crossed.json" --menu \
  "$d/mapstar_menu.json" "$d/grid_kl.json" "$d/marked_grid.json" "$d/target2_kl.json" "$d/klbridge.json" "$d/star_kl.json" "$d/shortkl_support.json" "$d/lattice_kl.json" "$d/fresh.json" "$d/complete_kl.json" "$d/multi_kl_5_12.json" "$d/multi_kl_6_20.json"
python3 -B "$d/entropic_finish.py" --input "$d/rebuilt_crossed.json" --output "$d/rebuilt_weights.json" --steps 7 --menu \
  "$d/entropic_support.json" "$d/complete_symrec.json" "$d/complete_tworec.json" "$d/orient_symrec.json" "$d/orient_tworec.json" "$d/tl_symrec.json" "$d/tl_tworec.json"
python3 -IBS r5_cert.py --data "$d/rebuilt_weights.json"
```

Running this recipe regenerated the released 37,571,552-byte JSON file byte for byte. Its SHA-256 is `20e51bebc0e4660f83b3cbd46670518928684eed84f96dfb600d77ae9831f0f6`. [Full reconstruction and exact replay](rebuild.log)

## Where the gap came from

Round 4's common diagonal coefficient was 4.081066975463. Its first KL comparison gave 4.080013814863 and the universal recurrence reached 4.076003904958. At the same input cap, uniform-only positivity left that number unchanged. Solving for a common and a KL cyclic curve of the same shape therefore accounted for only 0.005063071 of the improvement relative to the diagonal witness. The Round 4 one-law result exceeded 2.5 by 0.022746773 and the two-law result exceeded 5.25 by 0.124636031. The cyclic source with index 61 carried the largest cyclic multiplier in the common covering witness and the one-law witness. Index 74 carried the largest in the two-law witness. See `baseline.log`.

The new common bootstrap computes its diagonal, general and cyclic coefficients simultaneously. `minors.py` compares a posterior before and after independent inputs are exposed or removed from its observations. `channel.py` adds independent noise to a conditioning comparison. The reduction in information loss gives strictly stronger entropic transfer supports. `overlap.py` makes partial identifications between independent raw copies to compare two posterior reference costs. `reference.py` prices colored versions of the diagonal and KL geometries for the two-law theorem.

The final common diagonal is 4.030734080. The first KL comparison reaches 4.022089009. A recurrence for arbitrary reference laws crosses 4 on its tenth step and reaches 3.998086352 after 29 steps. The uniform-set control at the same cap attains the identical rational bound with no positive `klplus` row. The largest advance at the trial coefficient 4 came from Shannon inequalities between overlapping observations of the same input. A second grid allowed the number of observations in each of two independent posterior blocks to vary separately. That grid moved an earlier trial from 4.00062351 to 3.99975854. See [the full KL descent](crossed.log), [the single-family ablation](price_at_four.log) and [the final numerical map](mapdeep.log).

On the one-law and two-law side, ten preliminary transfers reached 2.447573313 and 5.235284743. Seven further paired transfers on typed conditioning spaces gave 2.434705193 and 5.215665151. The one-law identity bounds twice the displayed coefficient. See [the preliminary transfers](release_post.log) and [the last seven](entropic_finish.log).

## Other searches

- `expand.py`, `grow.py` and `homogeneous.py` substitute sums and conditioned groups for raw inputs, including substitutions in already substituted diagrams. `multichannel.py` examines rank-three quotient intervals and their duals in five- and six-channel kernels.
- `shared.py` enumerates quotient planes of a common label and three separately constructed posterior blocks. `paired.py` allows each independent cyclic pair its own flip. `clusters.py` examines two independent labels, each with two conditionally independent endpoints. The released certificate uses 32 positive `cluster_sub` multipliers from this geometry.
- `fano.py` scores all 60,194 positive weighted rank-three Fano orbits through total size 36 at a numerical LP solution. It adds 64 selected orbits and their dual diagrams to the detailed solve. The screen uses bounds on unpriced coordinates. Its minimum score is a search heuristic. The full rank-three LP was not run on all 60,194 orbits.
- `ranktwo.py` closes rank-two and corank-two weighted coordinates under single-column increments. `lattice5.py` coarsens active marked spaces along ordinary and dual intervals. `fresh.py` tries enlarged observation spaces for nonuniform-reference KL bounds. `klbridge.py` compares two coarsenings of the same observed space.
- `star_surface.py` builds comparisons across independent posterior lengths. `typed_lattice.py` searches coarsenings while preserving the original X/Y allocation. Its active rows supply the final entropic transfers.
- `mixtures.py` and `complete_mix.py` price positive rational simplex mixtures through four components. The latter first connects cross-distances through elementary entropy comparisons. A row tagged `ensemble` may have just two components. Count the components before interpreting a selected row as a three- or four-component improvement.
- `tangent5.py` samples the directions actually used by four objectives, then proposes supporting pairs for the inner problem. Its larger run sampled 113 normalizations and selected 22 additional tangents. Optimizer outputs in the discovery logs require rational recovery and replay before they can be used as theorem bounds.
- `profile.py`, `diagonal.py`, `rotation.py`, `skew.py` and `cross.py` explore additional profiles. Their auxiliary LPs are exploratory. Some cut off numerical feasible points while leaving the objective unchanged.

The release weights contain all data used in the theorem. The verifier checks 182 identities and 52,497 positive rational multipliers. Each identity stores one integer denominator, which lets the verifier accumulate integer contributions before the final coordinate divisions. For fractional outputs and source proofs see [the proof](../R5_PROOF.md). For runtime and stress coverage see [the exact replay](replay.log) and [the stress report](stress.log).
