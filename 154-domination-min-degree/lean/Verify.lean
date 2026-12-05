import Domination

#check (domination_min_degree_5 : ∀ {n : Nat} (G : SimpleGraph n),
  (∀ v : Fin n, 5 ≤ degree G v) → ∃ D : List (Fin n),
    D.Nodup ∧ IsDominating G D ∧ 3104 * D.length ≤ 1019 * n)
#check (domination_min_degree_6 : ∀ {n : Nat} (G : SimpleGraph n),
  (∀ v : Fin n, 6 ≤ degree G v) → ∃ D : List (Fin n),
    D.Nodup ∧ IsDominating G D ∧ 400 * D.length ≤ 121 * n)
#check (domination_min_degree_4 : ∀ {n : Nat} (G : SimpleGraph n),
  (∀ v : Fin n, 4 ≤ degree G v) → ∃ D : List (Fin n),
    D.Nodup ∧ IsDominating G D ∧ 369 * D.length ≤ 133 * n)

#print axioms domination_min_degree_5
#print axioms domination_min_degree_6
#print axioms domination_min_degree_4
#print axioms Domination.domination_bound
#print axioms Domination.good_move_exists
#print axioms Domination.Terminal.completion
#print axioms Domination.Terminal.total_charge
#print axioms Domination.Terminal.blue_budget
#print axioms Domination.Terminal.edge_paid
#print axioms Domination.Terminal.cycle_paid
#print axioms Domination.Terminal.isolate_paid
#print axioms Domination.Terminal.parallel_bound
#print axioms Domination.Terminal.square_hits
#print axioms Domination.Terminal.no_special_cycle
#print axioms Domination.pieces_of_no_move
#print axioms Domination.finish_of_good_moves
#print axioms Domination.residual_drop
#print axioms Domination.incidence_budget
#print axioms Domination.large_white_good
#print axioms Domination.stage_blue_good
#print axioms Domination.mixed_good
#print axioms Domination.triangle_good
#print axioms Domination.distance_three_good
#print axioms Domination.Regular.greedy_cover
#print axioms Domination.RegularBlock.no_four_nine
#print axioms Domination.RegularBlock.four_eleven_pair
#print axioms Domination.regular_component_good
#print axioms Domination.degree_reduction
#print axioms Domination.path_good
#print axioms Domination.blue_three_at_isolate_good
#print axioms Domination.blue_two_isolates_good
#print axioms Domination.head_certificates
#print axioms Domination.local_certificates
#print axioms Domination.charge_certificates
#print axioms Domination.pathCenters_cover
#print axioms Domination.cycle_cost_ratio
#print axioms Domination.Profiles.profile_counts
#print axioms Domination.Profiles.every_admissible_edge_paid
#print axioms Domination.Profiles.table_attained
#print axioms Domination.Counting.edge_expected_cost
#print axioms Domination.Counting.affordable_completion
#print axioms Domination.ClaimF.min_degree
#print axioms Domination.ClaimF.concrete_residual
#print axioms Domination.ClaimF.shared_isolate_counterexample

#print axioms Domination.ClaimF.counterexample
