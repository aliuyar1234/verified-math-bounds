import CrossingVariants
import Lean.Elab.Command
import Lean.Util.CollectAxioms

-- Finite-relation engines
#print axioms CrossingVariants.compress_size
#print axioms CrossingVariants.compress_inj
#print axioms CrossingVariants.compress_disjoint
#print axioms CrossingVariants.bipartite_hereditary
#print axioms CrossingVariants.canonical_cuts
#print axioms CrossingVariants.edgeCut_bipartite
#print axioms CrossingVariants.coloring_count
#print axioms CrossingVariants.colorings_complete
#print axioms CrossingVariants.colorings_distinct
#print axioms CrossingVariants.fair_sum
#print axioms CrossingVariants.cut_character_mean
#print axioms CrossingVariants.cut_edge_mean
#print axioms CrossingVariants.cut_conflict_mean
#print axioms CrossingVariants.fair_cut
#print axioms CrossingVariants.prune_bound
#print axioms CrossingVariants.priority_inequality
#print axioms CrossingVariants.pruning_priority
#print axioms CrossingVariants.order_average_eq
#print axioms CrossingVariants.vertex_splitting
#print axioms CrossingVariants.exact_degree_marginal
#print axioms CrossingVariants.vertex_bonus_marginal
#print axioms CrossingVariants.ordering_budget
#print axioms CrossingVariants.ordering_shapes
#print axioms CrossingVariants.reciprocal_binomial
#print axioms CrossingVariants.sampled_weight_closed
#print axioms CrossingVariants.sampled_bonus_closed
#print axioms CrossingVariants.bounded_power_sound
#print axioms CrossingVariants.amplified_global_line
#print axioms CrossingVariants.certified_ordering
#print axioms CrossingVariants.DrawingSemantics.marked
#print axioms CrossingVariants.gain_lattice_bound
#print axioms CrossingVariants.four_endpoint_loss
#print axioms CrossingVariants.lattice_rule
#print axioms CrossingVariants.final_vertex_sampling

-- Variant comparisons and the short fair-cut argument
#print axioms CrossingVariants.zero_relation_line
#print axioms CrossingVariants.cap_to_seed
#print axioms CrossingVariants.two_caps_seed
#print axioms CrossingVariants.weak_from_bipartite_cap
#print axioms CrossingVariants.triangle_from_caps
#print axioms CrossingVariants.weak_cut_line
#print axioms CrossingVariants.five_weak_affine
#print axioms CrossingVariants.five_weak_at_six
#print axioms CrossingVariants.weak_measure_dominates
#print axioms CrossingVariants.weak_measurement_comparison
#print axioms CrossingVariants.five_weak_measured_rows
#print axioms CrossingVariants.five_weak_rows
#print axioms CrossingVariants.both_starred_rows

-- All finite cubic rows
#print axioms CrossingVariants.row_odd_5
#print axioms CrossingVariants.row_odd_6
#print axioms CrossingVariants.row_odd_10
#print axioms CrossingVariants.row_odd_20
#print axioms CrossingVariants.row_odd_50
#print axioms CrossingVariants.row_odd_100
#print axioms CrossingVariants.row_odd_uncut_10
#print axioms CrossingVariants.row_odd_uncut_100
#print axioms CrossingVariants.row_star_7
#print axioms CrossingVariants.row_star_10
#print axioms CrossingVariants.row_star_100
#print axioms CrossingVariants.row_pair_9
#print axioms CrossingVariants.row_pair_10
#print axioms CrossingVariants.row_pair_100
#print axioms CrossingVariants.row_ang_17_4
#print axioms CrossingVariants.row_ang_28_5
#print axioms CrossingVariants.row_ang_10
#print axioms CrossingVariants.row_ang_100
#print axioms CrossingVariants.row_bi_75_16
#print axioms CrossingVariants.row_bi_57_10
#print axioms CrossingVariants.row_bi_10
#print axioms CrossingVariants.row_bi_11
#print axioms CrossingVariants.row_bi_100
#print axioms CrossingVariants.row_tri_9_2
#print axioms CrossingVariants.row_tri_6
#print axioms CrossingVariants.row_tri_10
#print axioms CrossingVariants.row_tri_replay_100
#print axioms CrossingVariants.row_tri_100
#print axioms CrossingVariants.row_sq_195_56
#print axioms CrossingVariants.row_sq_1963_500
#print axioms CrossingVariants.row_sq_23_5
#print axioms CrossingVariants.row_sq_11_2
#print axioms CrossingVariants.row_sq_10
#print axioms CrossingVariants.row_sq_100
#print axioms CrossingVariants.row_gi_61_20
#print axioms CrossingVariants.row_gi_899_250
#print axioms CrossingVariants.row_gi_21_5
#print axioms CrossingVariants.row_gi_112_25
#print axioms CrossingVariants.row_gi_5
#print axioms CrossingVariants.row_gi_10
#print axioms CrossingVariants.row_gi_100

-- Local-planarity consequences
#print axioms CrossingVariants.local_crossing_upper
#print axioms CrossingVariants.square_density
#print axioms CrossingVariants.cube_density
#print axioms CrossingVariants.affine_density
#print axioms CrossingVariants.density_bi_4
#print axioms CrossingVariants.density_bi_1273
#print axioms CrossingVariants.density_tri_4
#print axioms CrossingVariants.density_tri_1089
#print axioms CrossingVariants.density_sq_4
#print axioms CrossingVariants.density_sq_1267
#print axioms CrossingVariants.density_gi_4
#print axioms CrossingVariants.density_gi_1655
#print axioms CrossingVariants.density_tri_bekos_3
#print axioms CrossingVariants.density_tri_goetze_3
#print axioms CrossingVariants.density_sq_bekos_2
#print axioms CrossingVariants.density_sq_bekos_3
#print axioms CrossingVariants.density_sq_goetze_3
#print axioms CrossingVariants.density_gi_bekos_2
#print axioms CrossingVariants.density_gi_bekos_3
#print axioms CrossingVariants.density_gi_goetze_3
#print axioms CrossingVariants.small_planar_comparisons

#print axioms CrossingVariants.local_handshake
#print axioms CrossingVariants.LocalWitness.upper
#print axioms CrossingVariants.local_square
#print axioms CrossingVariants.local_small
#print axioms CrossingVariants.local_cube
#print axioms CrossingVariants.local_tri_bekos_3
#print axioms CrossingVariants.local_tri_goetze_3
#print axioms CrossingVariants.local_sq_bekos_2
#print axioms CrossingVariants.local_sq_bekos_3
#print axioms CrossingVariants.local_sq_goetze_3
#print axioms CrossingVariants.local_gi_bekos_2
#print axioms CrossingVariants.local_gi_bekos_3
#print axioms CrossingVariants.local_gi_goetze_3
#print axioms CrossingVariants.local_bi_4
#print axioms CrossingVariants.local_bi_1273
#print axioms CrossingVariants.local_tri_4
#print axioms CrossingVariants.local_tri_1089
#print axioms CrossingVariants.local_sq_4
#print axioms CrossingVariants.local_sq_1267
#print axioms CrossingVariants.local_gi_4
#print axioms CrossingVariants.local_gi_1655
#print axioms CrossingVariants.local_quartic_80
#print axioms CrossingVariants.local_quartic_165

-- Path construction and quartic consequences
#print axioms CrossingVariants.split_no_four_cycle
#print axioms CrossingVariants.wedges_length
#print axioms CrossingVariants.wedge_distinct
#print axioms CrossingVariants.wedge_no_reverse
#print axioms CrossingVariants.wedge_once
#print axioms CrossingVariants.path_graph_edge_count
#print axioms CrossingVariants.path_graph_vertex_count
#print axioms CrossingVariants.block_wedge_count
#print axioms CrossingVariants.split_degrees
#print axioms CrossingVariants.split_paths
#print axioms CrossingVariants.sum_squares
#print axioms CrossingVariants.split_path_cauchy
#print axioms CrossingVariants.path_quadratic
#print axioms CrossingVariants.path_cube
#print axioms CrossingVariants.split_delta
#print axioms CrossingVariants.path_lower
#print axioms CrossingVariants.divide_bundles
#print axioms CrossingVariants.path_division
#print axioms CrossingVariants.quartic_equation_eight
#print axioms CrossingVariants.quartic_mono
#print axioms CrossingVariants.quartic_25
#print axioms CrossingVariants.quartic_30
#print axioms CrossingVariants.quartic_40
#print axioms CrossingVariants.quartic_50
#print axioms CrossingVariants.quartic_100
#print axioms CrossingVariants.quartic_density_80
#print axioms CrossingVariants.quartic_density_165
#print axioms CrossingVariants.geometric_headlines

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[index.toNat]!
    unless moduleName.getRoot == `CrossingVariants do continue
    count := count + 1
    if let .axiomInfo _ := info then
      throwError "Unexpected assumption in {moduleName} at {name}"
    if let .thmInfo _ := info then
      proofs := proofs + 1
      for dep in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected dependency {dep} in {name}"
  if proofs == 0 then throwError "No project theorems found"
  logInfo m!"Verified {count} project declarations and the logical dependencies of {proofs} theorems."
