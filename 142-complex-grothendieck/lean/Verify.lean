import Grothendieck
import Grothendieck.BinaryLiteral
import Grothendieck.FieldData.K48
import Grothendieck.FieldData.K49
import Grothendieck.HelperData.Compact12
import Grothendieck.LayerData.Pilot21
import Grothendieck.LayerData.Pilot23
import Grothendieck.RadialData.Expanded49
import Grothendieck.ScaleData.M00
import Grothendieck.ScaleData.M01
import Grothendieck.SpectrumData.FirstLine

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
#inspect_dependencies Grothendieck.Harmonic.kernel_valid
#inspect_dependencies Grothendieck.Harmonic.kernel_charge
#inspect_dependencies Grothendieck.Harmonic.response_laurent
#inspect_dependencies Grothendieck.Radial.amplitude_enclosure
#inspect_dependencies Grothendieck.taylorCoefficient_integral
#inspect_dependencies Grothendieck.densityKernel_taylorCoefficient
#inspect_dependencies Grothendieck.densityKernel_coefficient_integral
#inspect_dependencies Grothendieck.mehler_wick_coefficient
#inspect_dependencies Grothendieck.diagonalDensity_wick_coefficient
#inspect_dependencies Grothendieck.taylor_prepared_product
#inspect_dependencies Grothendieck.independent_product_integral
#inspect_dependencies Grothendieck.densityKernel_zero
#inspect_dependencies Grothendieck.densityKernel_energy_formula
#inspect_dependencies Grothendieck.Harmonic.response_fourier
#inspect_dependencies Grothendieck.Harmonic.cellMode_wick_integral
#inspect_dependencies Grothendieck.Harmonic.binnedRule_projection
#inspect_dependencies Grothendieck.Harmonic.binnedRule_energy
#inspect_dependencies Grothendieck.Radial.Sample.ten_projections
#inspect_dependencies Grothendieck.analytic_hardy_tail
#inspect_dependencies Grothendieck.Harmonic.projectionEnergy_enclosure
#inspect_dependencies Grothendieck.Harmonic.sparseProjection_contains
#inspect_dependencies Grothendieck.Covariance.strong_tail
#inspect_dependencies Grothendieck.Covariance.mild_tail
#inspect_dependencies Grothendieck.Harmonic.continuation_real
#inspect_dependencies Grothendieck.Harmonic.comparison_of_contracted_gain
#inspect_dependencies Grothendieck.Harmonic.coefficientEnclosure_correct
#inspect_dependencies Grothendieck.Radial.moments_contains
#inspect_dependencies Grothendieck.Pure.helper_energy
#inspect_dependencies Grothendieck.Pure.phaseWick_closed
#inspect_dependencies Grothendieck.Pure.plainWick_closed
#inspect_dependencies Grothendieck.Pure.helper_taylor
#inspect_dependencies Grothendieck.Harmonic.Leading.binValue_contains
#inspect_dependencies Grothendieck.Harmonic.fixedPackedCoefficient_correct
#inspect_dependencies Grothendieck.Harmonic.Leading.dot_correct
#inspect_dependencies Grothendieck.Harmonic.Leading.mixture_leading
#inspect_dependencies Grothendieck.Pure.finite_mass
#inspect_dependencies Grothendieck.Harmonic.helper_odd_tail
#inspect_dependencies Grothendieck.Radial.wickCell_eq_cell
#inspect_dependencies Grothendieck.Radial.state_contains
#inspect_dependencies Grothendieck.Radial.expSeed_contains
#inspect_dependencies Grothendieck.Radial.primitiveSeed_contains
#inspect_dependencies Grothendieck.Radial.HighSample.enclosure
#inspect_dependencies Grothendieck.Radial.columnCheck_correct
#inspect_dependencies Grothendieck.Harmonic.spectral_row
#inspect_dependencies Grothendieck.Harmonic.matrixWord_digit
#inspect_dependencies Grothendieck.Harmonic.quantizedEnergy_error
#inspect_dependencies Grothendieck.Harmonic.comparison_of_finite_debt
#inspect_dependencies Grothendieck.Radial.CertifiedColumn.contains
#inspect_dependencies Grothendieck.Harmonic.tickMode_error
#inspect_dependencies Grothendieck.Harmonic.preCoefficient_abs
#inspect_dependencies Grothendieck.Harmonic.angularCenter_error
#inspect_dependencies Grothendieck.Harmonic.projectionWord_digit
#inspect_dependencies Grothendieck.Harmonic.packedPolynomial_digit
#inspect_dependencies Grothendieck.Harmonic.rationalDebt_correct

#inspect_dependencies Grothendieck.Harmonic.Frozen.debt_le
#inspect_dependencies Grothendieck.Harmonic.Data.comparison_of_angular_rows
#inspect_dependencies Grothendieck.Harmonic.Data.layerFits23
#inspect_dependencies Grothendieck.Harmonic.Data.fitted23

#check Grothendieck.haagerup_conjecture_disproof
#print axioms Grothendieck.haagerup_conjecture_disproof

/- Include private declarations using their original namespace. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    if (`Grothendieck).isPrefixOf (privateToUserName decl) then
      count := count + 1
      for dep in ← collectAxioms decl do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected dependency {dep} in {decl}"
  logInfo m!"Audited {count} Grothendieck declarations"
