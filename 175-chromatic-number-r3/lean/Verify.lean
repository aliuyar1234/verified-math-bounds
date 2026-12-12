module

import Track175
import Lean

open Lean Elab Command

#check Track175.line_density_bound
#print axioms Track175.line_density_bound
#check Track175.line_coloring_bound
#print axioms Track175.line_coloring_bound
#check Track175.no_eight_conull_of_density
#print axioms Track175.no_eight_conull_of_density
#check Track175.nine_of_density
#print axioms Track175.nine_of_density
#check Track175.m₁_of_periodic
#print axioms Track175.m₁_of_periodic
#check Track175.sinc_moment
#print axioms Track175.sinc_moment
#check Track175.cosine_moment
#print axioms Track175.cosine_moment
#check Track175.line_nonneg
#print axioms Track175.line_nonneg
#check Track175.Bessel.radial_derivative
#print axioms Track175.Bessel.radial_derivative
#check Track175.Bessel.projection
#print axioms Track175.Bessel.projection
#check Track175.Bessel.parity_sum
#print axioms Track175.Bessel.parity_sum
#check Track175.Bessel.mean_square_derivative
#print axioms Track175.Bessel.mean_square_derivative
#check Track175.Legendre.record_precision
#print axioms Track175.Legendre.record_precision
#check Track175.Legendre.error_energy
#print axioms Track175.Legendre.error_energy
#check Track175.Gram.multipliers_psd
#print axioms Track175.Gram.multipliers_psd
#check Track175.Words.actual_links
#print axioms Track175.Words.actual_links
#check Track175.Words.prefix_agreement
#print axioms Track175.Words.prefix_agreement
#check Track175.Words.sequence_bound
#print axioms Track175.Words.sequence_bound
#check Track175.Words.high_angle
#print axioms Track175.Words.high_angle
#check Track175.Words.passes_all
#print axioms Track175.Words.passes_all
#check Track175.Words.low_psd
#print axioms Track175.Words.low_psd
#check Track175.Words.high_psd
#print axioms Track175.Words.high_psd
#check Track175.Words.residual_identity
#print axioms Track175.Words.residual_identity
#check Track175.Words.residual_psd
#print axioms Track175.Words.residual_psd
#check Track175.Record.front
#print axioms Track175.Record.front
#check Track175.Record.outer
#print axioms Track175.Record.outer
#check Track175.Record.interior_iff
#print axioms Track175.Record.interior_iff
#check Track175.Record.witness_sum
#print axioms Track175.Record.witness_sum
#check Track175.Record.cost_iff
#print axioms Track175.Record.cost_iff
#check Track175.Triangle.realized_cuts
#print axioms Track175.Triangle.realized_cuts
#check Track175.Rotation.wave_average
#print axioms Track175.Rotation.wave_average
#check Track175.Rotation.pair_mean
#print axioms Track175.Rotation.pair_mean
#check Track175.Occupation.triangle_cost
#print axioms Track175.Occupation.triangle_cost
#check Track175.Occupation.occupied_positive
#print axioms Track175.Occupation.occupied_positive
#check Track175.Occupation.vacant_positive
#print axioms Track175.Occupation.vacant_positive
#check Track175.Occupation.vacant_pair
#print axioms Track175.Occupation.vacant_pair
#check Track175.Occupation.empty_shell
#print axioms Track175.Occupation.empty_shell
#check Track175.ScalarBook.scalar_identity
#print axioms Track175.ScalarBook.scalar_identity
#check Track175.ScalarBook.paid_scalar
#print axioms Track175.ScalarBook.paid_scalar
#check Track175.ScalarBook.shell_eq
#print axioms Track175.ScalarBook.shell_eq
#check Track175.ScalarBook.degree_psd
#print axioms Track175.ScalarBook.degree_psd
#check Track175.ScalarBook.radii_agree
#print axioms Track175.ScalarBook.radii_agree
#check Track175.ScalarBook.background_charge
#print axioms Track175.ScalarBook.background_charge
#check Track175.Rotation.coord_law
#print axioms Track175.Rotation.coord_law
#check Track175.Rotation.bessel_average
#print axioms Track175.Rotation.bessel_average
#check Track175.Legendre.orthogonal
#print axioms Track175.Legendre.orthogonal
#check Track175.Legendre.normalized
#print axioms Track175.Legendre.normalized
#check Track175.Rotation.Span.reproduce
#print axioms Track175.Rotation.Span.reproduce
#check Track175.Rotation.circle_deg
#print axioms Track175.Rotation.circle_deg
#check Track175.Rotation.cosine_shifted
#print axioms Track175.Rotation.cosine_shifted
#check Track175.Rotation.funk_hecke
#print axioms Track175.Rotation.funk_hecke
#check Track175.Rotation.addition_moment
#print axioms Track175.Rotation.addition_moment
#check Track175.Occupation.continuous_triple
#print axioms Track175.Occupation.continuous_triple
#check Track175.Occupation.full_energy
#print axioms Track175.Occupation.full_energy
#check Track175.Occupation.full_diag_sum
#print axioms Track175.Occupation.full_diag_sum
#check Track175.Occupation.full_parity
#print axioms Track175.Occupation.full_parity
#check Track175.Occupation.proj_occupied
#print axioms Track175.Occupation.proj_occupied
#check Track175.Occupation.proj_vacant
#print axioms Track175.Occupation.proj_vacant
#check Track175.Occupation.unit_proj
#print axioms Track175.Occupation.unit_proj
#check Track175.Occupation.missing_sq
#print axioms Track175.Occupation.missing_sq
#check Track175.Occupation.occupied_series
#print axioms Track175.Occupation.occupied_series
#check Track175.Occupation.occupied_diagonal
#print axioms Track175.Occupation.occupied_diagonal
#check Track175.ScalarBook.link_series
#print axioms Track175.ScalarBook.link_series
#check Track175.ScalarBook.trace_rank
#print axioms Track175.ScalarBook.trace_rank
#check Track175.ScalarBook.residual_trace
#print axioms Track175.ScalarBook.residual_trace
#check Track175.Occupation.diff_empty
#print axioms Track175.Occupation.diff_empty
#check Track175.Occupation.mixed_limit
#print axioms Track175.Occupation.mixed_limit
#check Track175.Occupation.square_limit
#print axioms Track175.Occupation.square_limit
#check Track175.ScalarBook.covariance_bound
#print axioms Track175.ScalarBook.covariance_bound
#check Track175.ScalarBook.occupied_residual
#print axioms Track175.ScalarBook.occupied_residual
#check Track175.ScalarBook.derivative_trace
#print axioms Track175.ScalarBook.derivative_trace
#check Track175.ScalarBook.vacancy_bound
#print axioms Track175.ScalarBook.vacancy_bound
#check Track175.ScalarBook.parity_series
#print axioms Track175.ScalarBook.parity_series
#check Track175.ScalarBook.total_price
#print axioms Track175.ScalarBook.total_price
#check Track175.ScalarBook.degree_bound
#print axioms Track175.ScalarBook.degree_bound
#check Track175.ScalarBook.shell_bound
#print axioms Track175.ScalarBook.shell_bound
#check Track175.ScalarBook.spectral_bound
#print axioms Track175.ScalarBook.spectral_bound
#check Track175.Record.cost
#print axioms Track175.Record.cost
#check Track175.Record.theoremA_of_middle
#print axioms Track175.Record.theoremA_of_middle
#check Track175.Interval.witness_band
#print axioms Track175.Interval.witness_band
#check Track175.Interval.intercept
#print axioms Track175.Interval.intercept
#check Track175.Interval.Perturbation.bound
#print axioms Track175.Interval.Perturbation.bound
#check Track175.Interval.Exact.trig_error
#print axioms Track175.Interval.Exact.trig_error
#check Track175.Interval.Exact.bessel_error
#print axioms Track175.Interval.Exact.bessel_error
#check Track175.Interval.Exact.slope_error
#print axioms Track175.Interval.Exact.slope_error
#check Track175.Interval.Exact.matrix_link
#print axioms Track175.Interval.Exact.matrix_link
#check Track175.Interval.Exact.scalar_link
#print axioms Track175.Interval.Exact.scalar_link
#check Track175.Interval.Exact.total_real
#print axioms Track175.Interval.Exact.total_real
#check Track175.Interval.Exact.shell_error
#print axioms Track175.Interval.Exact.shell_error
#check Track175.Interval.Exact.node_valid
#print axioms Track175.Interval.Exact.node_valid
#check Track175.Interval.Grid.book_valid
#print axioms Track175.Interval.Grid.book_valid
#check Track175.Interval.Grid.tables_valid
#print axioms Track175.Interval.Grid.tables_valid
#check Track175.Interval.Grid.reconstruct
#print axioms Track175.Interval.Grid.reconstruct
#check Track175.Interval.Grid.cover
#print axioms Track175.Interval.Grid.cover
#check Track175.Record.witness_nonneg
#print axioms Track175.Record.witness_nonneg
#check Track175.Record.interior
#print axioms Track175.Record.interior
#check Track175.Record.theoremA
#print axioms Track175.Record.theoremA
#check Track175.density_bound
#print axioms Track175.density_bound
#check Track175.coloring_bound
#print axioms Track175.coloring_bound
#check Track175.theoremA
#print axioms Track175.theoremA
#check Track175.Record.origin
#print axioms Track175.Record.origin
#check Track175.Record.tail
#print axioms Track175.Record.tail
#check Track175.Record.theoremA_of_interior_and_cost
#print axioms Track175.Record.theoremA_of_interior_and_cost

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    if (`Track175).isPrefixOf (privateToUserName decl) then
      count := count + 1
      for dep in ← collectAxioms decl do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected dependency {dep} in {decl}"
  logInfo m!"Audited {count} Track175 declarations"
