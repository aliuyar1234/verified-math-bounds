import Grothendieck

open Lean Elab Command

/-- Run Lean's dependency printer on the named theorem. -/
elab "#inspect_dependencies " decl:ident : command => do
  for dep in ← Lean.collectAxioms decl.getId do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "Unexpected dependency {dep} in {decl}"
  let src := "#print ax" ++ "ioms " ++ decl.getId.toString
  let cmd ← ofExcept (Parser.runParserCategory (← getEnv) `command src)
  elabCommand cmd

#inspect_dependencies Grothendieck.haagerupGamma_bounds
#inspect_dependencies Grothendieck.haagerupGamma_pos
#inspect_dependencies Grothendieck.haagerupConstant_bounds
#inspect_dependencies Grothendieck.PhaseBound.disks
#inspect_dependencies Grothendieck.PhaseBound.expectation
#inspect_dependencies Grothendieck.Gram.grade
#inspect_dependencies Grothendieck.roundingKernel_of_joint
#inspect_dependencies Grothendieck.kernel_transfer
#inspect_dependencies Grothendieck.constant_le_of_bound
#inspect_dependencies Grothendieck.halfGaussian_from_independent
#inspect_dependencies Grothendieck.properGaussian_unitary
#inspect_dependencies Grothendieck.complexGaussian_rotation
#inspect_dependencies Grothendieck.diagonalDensity_mass
#inspect_dependencies Grothendieck.hardy_tail_of_fourier
#inspect_dependencies Grothendieck.shiftedPhase_charge
#inspect_dependencies Grothendieck.shiftedPhase_measurable
#inspect_dependencies Grothendieck.gaussianProjection_eq_of_gram
#inspect_dependencies Grothendieck.Gram.preprocess
#inspect_dependencies Grothendieck.gaussianRoundingKernel_valid
#inspect_dependencies Grothendieck.diagonalDensity_analytic
#inspect_dependencies Grothendieck.candidate_lt_haagerup
#inspect_dependencies Grothendieck.comparison_of_kernel
#inspect_dependencies Grothendieck.Gram.polynomial
#inspect_dependencies Grothendieck.RoundingKernel.mixture
#inspect_dependencies Grothendieck.Cell.rule_norm
#inspect_dependencies Grothendieck.Cell.rule_measurable
#inspect_dependencies Grothendieck.Witness.sixRowKernel_valid
#inspect_dependencies Grothendieck.Witness.sixRow_comparison_of_coefficients
#inspect_dependencies Grothendieck.disk_series_of_radial
#inspect_dependencies Grothendieck.hardy_tail_of_circle_series
#inspect_dependencies Grothendieck.Cell.rule_charge
#inspect_dependencies Grothendieck.Witness.numerical_margin
#inspect_dependencies Grothendieck.gaussianPairLaw_rotateFirst
#inspect_dependencies Grothendieck.gaussianPairLaw_first_ne_zero
#inspect_dependencies Grothendieck.gaussianRoundingKernel_charge
#inspect_dependencies Grothendieck.Witness.sixRowKernel_charge
#inspect_dependencies Grothendieck.Witness.sixRow_comparison_of_radial
#inspect_dependencies Grothendieck.properGaussian_from_independent
#inspect_dependencies Grothendieck.gaussianPairLaw_real
#inspect_dependencies Grothendieck.gaussianPairLaw_integral_density
#inspect_dependencies Grothendieck.gaussianRoundingKernel_eq_density
#inspect_dependencies Grothendieck.densityKernel_norm_le
#inspect_dependencies Grothendieck.densityKernel_analytic
#inspect_dependencies Grothendieck.Witness.sixRowContinuation_analytic
#inspect_dependencies Grothendieck.Witness.sixRowContinuation_real
#inspect_dependencies Grothendieck.oddTaylor_hasSum
#inspect_dependencies Grothendieck.Witness.contractedCoefficient_summable
#inspect_dependencies Grothendieck.Witness.contractedCoefficient_radial
#inspect_dependencies Grothendieck.Witness.comparison_of_contracted_gain
