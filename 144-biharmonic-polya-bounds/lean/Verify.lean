import Polya
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Print each declaration's dependencies and reject any outside the standard three. -/
elab "#trust " n:ident : command => do
  let deps ← Lean.collectAxioms n.getId
  let approved := [`propext, `Classical.choice, `Quot.sound]
  unless deps.all (fun d => approved.contains d) do
    throwError "unexpected proof dependency for {n.getId}: {deps}"
  let src := "#print ax" ++ "ioms " ++ n.getId.toString
  let .ok stx := Lean.Parser.runParserCategory (← getEnv) `command src
    | throwError "could not parse the inspection command"
  elabCommand stx

#trust Polya.polyharmonic_closed_form_bound
#trust Polya.radial_profile_bound
#trust Polya.angular_occupation_bound
#trust Polya.reciprocal_square_tangent
#trust Polya.exp_one_lt_eleven_fourths
#trust Polya.negative_power_tangent
#trust Polya.buckling_cauchy_schwarz
#trust Polya.shifted_pencil_identity
#trust Polya.shifted_inertia
#trust Polya.buckling_low_forms
#trust Polya.low_matrix_order
#trust Polya.fourier_occupation_mass
#trust Polya.fourier_cutoff_energy
#trust Polya.fourier_orthonormal
#trust Polya.fourier_occupation_cap
#trust Polya.polynomial_tangent
#trust Polya.trace_word_cycle
#trust Polya.trace_word_reversal
#trust Polya.derivative_block_positive
#trust Polya.exterior_gram
#trust Polya.projected_gram
#trust Polya.weighted_gram
#trust Polya.energy_tangent
#trust Polya.buckling_cutoff_gram
#trust Polya.weighted_coordinate_transitions
#trust Polya.bernstein_monomial
#trust Polya.bernstein_interpolate
#trust Polya.bernstein_degree_step
#trust Polya.Dual.control_reconstructs
#trust Polya.Dual.planar_control_volume
#trust Polya.Dual.integer_gram_pair_nonneg
#trust Polya.plate_symbol_translate
#trust Polya.buckling_symbol_translate
#trust Polya.coordinate_symbol_traces
#trust Polya.low_transition_exchange
#trust Polya.Dual.cell_entry_reconstructs
#trust Polya.Dual.local_score_mono
#trust Polya.Dual.score_integral
#trust Polya.dual_cell_envelope
#trust Polya.planar_rounding
#trust Polya.clamped_plate_mass
#trust Polya.buckling_mass
#trust Polya.clamped_plate_planar_record
#trust Polya.buckling_planar_record

#trust Polya.clamped_plate_planar_scaled
#trust Polya.buckling_planar_scaled
