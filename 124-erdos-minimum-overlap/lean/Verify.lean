import MinimumOverlap
open Lean Elab Command

elab "#dependencies " decl:ident : command => do
  let deps ← Lean.collectAxioms decl.getId
  for dep in deps do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "Unexpected dependency {dep} in {decl}"
  logInfo m!"{decl.getId}: {deps}"

#dependencies MinimumOverlap.literal_lower_bound
#dependencies MinimumOverlap.literal_lift_fails
#dependencies MinimumOverlap.four_cells_corrected_peak
#dependencies MinimumOverlap.interpolate
#dependencies MinimumOverlap.discrete_nat_of_continuous
#dependencies MinimumOverlap.symmetric_lag_subadditive
#dependencies MinimumOverlap.profile_lag_inequalities
#dependencies MinimumOverlap.Certificate.gram_certificate
#dependencies MinimumOverlap.Certificate.FiveBins.positive_semidefinite
#dependencies MinimumOverlap.Certificate.OuterMatrix.positive_semidefinite
#dependencies MinimumOverlap.Certificate.R2.central_positive
#dependencies MinimumOverlap.Certificate.R2.outer_floor

#dependencies MinimumOverlap.Certificate.Dual.Coeffs.bump_value
#dependencies MinimumOverlap.Certificate.Dual.Coeffs.box_upper
#dependencies MinimumOverlap.Certificate.Dual.Packed.positiveCoefficients_code

run_cmd do
  for i in [:70] do
    let decl := Name.str `MinimumOverlap.Certificate.Dual.R2 ("bounds" ++ toString i)
    unless (← getEnv).contains decl do throwError "Missing lag certificate {decl}"
    for dep in ← Lean.collectAxioms decl do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "Unexpected dependency {dep} in {decl}"
  logInfo "Verified dependencies of all 70 integer lag calculations."

#dependencies MinimumOverlap.grid_correlation
#dependencies MinimumOverlap.grid_spin_energy
#dependencies MinimumOverlap.profile_small_lag
#dependencies MinimumOverlap.smooth_refine
#dependencies MinimumOverlap.Certificate.odd_clique
#dependencies MinimumOverlap.Certificate.GramRows.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf0.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf1.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf2.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf3.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf4.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf5.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf6.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf7.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf8.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf9.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf10.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf11.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf12.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf13.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf14.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf15.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf16.positive_semidefinite
#dependencies MinimumOverlap.Certificate.Leaf17.positive_semidefinite
#dependencies MinimumOverlap.smooth_tent
#dependencies MinimumOverlap.periodic_variance
#dependencies MinimumOverlap.Certificate.Dual.Terms.packed_upper
#dependencies MinimumOverlap.gridMoment_mean
#dependencies MinimumOverlap.gridMoment_variance
#dependencies MinimumOverlap.grid_bessel_bound
#dependencies MinimumOverlap.deficit_interval
#dependencies MinimumOverlap.weighted_grid_identity
#dependencies MinimumOverlap.Certificate.Forms.nonneg_of_matrix
#dependencies MinimumOverlap.Certificate.Forms.cut_nonnegative
#dependencies MinimumOverlap.Certificate.Forms.model_pointwise
#dependencies MinimumOverlap.Certificate.Dual.program_upper
#dependencies MinimumOverlap.Certificate.Dual.R2.all_prices
#dependencies MinimumOverlap.Certificate.Binding.source_price
#dependencies MinimumOverlap.Certificate.Binding.mixture_upper
#dependencies MinimumOverlap.Certificate.Binding.central_gap

#dependencies MinimumOverlap.Certificate.Forms.model_expectation
#dependencies MinimumOverlap.Certificate.Forms.diagonal_threshold
#dependencies MinimumOverlap.Certificate.Source0.binding_bound
#dependencies MinimumOverlap.Certificate.Source1.tuned_bound
run_cmd do
  for i in [:19] do
    let ns := Name.str `MinimumOverlap.Certificate ("Source" ++ toString i)
    let decl := Name.str ns "physical_residual"
    unless (← getEnv).contains decl do throwError "Missing source polynomial equality {decl}"
    for dep in ← Lean.collectAxioms decl do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "Unexpected dependency {dep} in {decl}"
  logInfo "Verified dependencies of all 19 source polynomial certificates."

#dependencies MinimumOverlap.continuous_lower_bound
#dependencies MinimumOverlap.discrete_lower_bound

open MeasureTheory in
example (f : ℝ → ℝ) (hf : Measurable f) (hs : Function.support f ⊆ Set.Icc (0 : ℝ) 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x) = 1) (M : ℝ)
    (cap : ∀ t : ℝ, (∫ x, f x * (Set.Icc (0 : ℝ) 2).indicator (fun y => 1-f y) (x+t)) ≤ M) :
    (380635951724713 : ℝ)/10^15 ≤ M :=
  MinimumOverlap.continuous_lower_bound f hf hs hb hm M cap

example {n : ℕ} (hn : 0<n) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (2*n)) (hc : A.card=n) :
    ∃ k : ℤ, ((380635951724713:ℝ)/10^15)*n ≤ ((A.filter (fun a : ℕ =>
      (a:ℤ)+k ∈ (Finset.Icc 1 (2*n) \ A).image (fun b : ℕ => (b:ℤ)))).card:ℝ) :=
  MinimumOverlap.discrete_lower_bound hn A hA hc
