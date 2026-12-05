import LonelyRunner

open LonelyRunner

open MeasureTheory

example (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) (hc : V.card < 2^116) :
    (1:ℝ)/2^117 < (volume (uncovered V (1/(2*V.card)))).toReal :=
  uncovered_measure_below_two_pow_116 hn hp hc

example (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) (hc : V.card < 2^117) :
    ∃ t : ℝ, ∀ v ∈ V, (1+1/((2:ℝ)^117-1))/(2*V.card) < distZ (v*t) :=
  universal_gap_below_two_pow_117 hn hp hc

example (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) (hc : V.card ≤ 7) :
    (630289:ℝ)/10^7 < (volume (uncovered V (1/(2*V.card)))).toReal :=
  sparse_measure_card_le_seven hn hp hc

example (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) (hc : V.card ≤ 5) :
    ∃ t : ℝ, ∀ v ∈ V, (119018:ℝ)/(100000*2*V.card) < distZ (v*t) :=
  sparse_gap_card_le_five hn hp hc

example (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) (hs : SparsePairs V) :
    (630289:ℝ)/10^7 < (volume (uncovered V (1/(2*V.card)))).toReal :=
  lonely_runner_sparse_measure V hn hp hs

example (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) (hs : SparsePairs V) :
    ∃ t : ℝ, ∀ v ∈ V, (119018:ℝ)/(100000*2*V.card) < distZ (v*t) :=
  lonely_runner_sparse_gap V hn hp hs

#print axioms distZ_eq_iInf
#print axioms fourier_uncovered_bound
#print axioms baseline_fourier_measure
#print axioms uncovered_measure_below_two_pow_116
#print axioms universal_gap_below_two_pow_117
#print axioms sparse_measure_card_le_seven
#print axioms sparse_gap_card_le_five
#print axioms uniform_far_cap
#print axioms pareto_far_cap
#print axioms uniform_certificate
#print axioms pareto_certificate
#print axioms chebyshevStep_lower
#print axioms covered_dilation
#print axioms gap_of_uncovered_measure

#print axioms chebyshevSlope_bound
#print axioms removed_centers_measure
#print axioms r3_deletion_budget
#print axioms r3_bounds_of_many_close_predecessors

#print axioms excessMass_dilation
#print axioms two_radius_bound
#print axioms pair_overlap
#print axioms sparse_baseline_mass
#print axioms sparse_enlarged_mass
#print axioms lonely_runner_sparse_measure
#print axioms lonely_runner_sparse_gap
#print axioms dense_layer_mass
#print axioms dense_threshold_selection
#print axioms valuation_graph_selection
#print axioms dense_maximal_rectangle
#print axioms valuation_probability_bound
#print axioms rectangle_probability_bound
#print axioms schur_edge_count
#print axioms schur_two_type_weights
#print axioms universal_bounds_of_layer_upper
#print axioms factorial_remainder
#print axioms factorial_vonMangoldt_sum
#print axioms psi_mod210
#print axioms theta_tail_mod210

#print axioms smallPrimeTable_length
#print axioms mem_smallPrimeTable
#print axioms sieve_euler_product_lt_two
#print axioms large_prime_tail
#print axioms rough_density_prime_range
#print axioms sum_totient_ratio
#print axioms sieveWeight_norm
#print axioms harmonic_le_sieveDenom
#print axioms sieveWeight_inversion
#print axioms divisor_quadratic_form
#print axioms rough_sieve_upper
#print axioms rough_density_all

#print axioms prime_reference
#print axioms prime_band_totals
#print axioms good_edges_budget
#print axioms valuationGain_fixed_parts
#print axioms oriented_edge_budgets
#print axioms reconstruct_vertex
#print axioms full_height_le_parts
#print axioms separated_axis_density
#print axioms separated_interior_density
#print axioms hyperbola_kernel_bound
#print axioms separated_two_axis_row
#print axioms separated_interior_row
#print axioms signed_smooth_overflow
#print axioms one_sided_smooth_overflow
#print axioms signed_euler_constant
#print axioms one_sided_euler_constant
#print axioms density_switch_primary
#print axioms unit_deletion_budget
#print axioms final_density_contradiction
#print axioms dense_deviation_lipschitz
#print axioms dense_product_cap
#print axioms threshold_edge_budgets
#print axioms graph_quality_mass
#print axioms quality_to_operator
#print axioms gridEnvelope_integral
#print axioms envelope_certified
#print axioms certifiedEnvelope_integral
#print axioms selected_reference_graph
#print axioms cell_operator_budget
#print axioms continuous_slab_budgets
#print axioms chosen_cell_geometry
#print axioms incident_edge_separation
#print axioms separated_class_count
#print axioms inclusive_class_count
#print axioms distinct_class_count
#print axioms removed_unit_edges
#print axioms dyadic_groups_cost
#print axioms numerator_overflow_cost
#print axioms denominator_overflow_cost
#print axioms combined_graph_cost
#print axioms operator_contradiction
#print axioms exclude_selected_rectangle
#print axioms lonely_runner_uncovered_measure
#print axioms lonely_runner_universal_gap
