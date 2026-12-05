import DiffBases.HeadlineReductions
import DiffBases.SingleRejection

open MeasureTheory Set Real

namespace DiffBases.Certificate

private theorem line_seed_square : lineBranches.all (fun b ↦ 0 < mul b.1.radius b.1.radius) = true := by decide +kernel
private theorem diameter_seed_square : diameterBranches.all (fun b ↦ 0 < mul b.1.radius b.1.radius) = true := by decide +kernel

theorem line_rejection : LineRejection := by
  intro f hf hint hnn hi floor j scalar hz hδ C
  have sq : 0 < mul (lineEntry j).1.radius (lineEntry j).1.radius :=
    of_decide_eq_true (List.all_eq_true.mp line_seed_square _ (show lineEntry j ∈ lineBranches from List.getElem_mem ..))
  constructor
  · intro index hw
    apply single_rejection hf hint hnn hi (line_lag_configuration f _) (Or.inr rfl) floor scalar C
      (line_arc_costs hf hint hnn hi floor j scalar hδ C.fourier) (by norm_num) (by norm_num) (by norm_num) sq hδ
      (line_slope_sound j) _ index hw
    intro _ ρ small p hin
    rw [centered_overlap_mass]
    have B := domain_box_bounds C.domain_eq
    have ha : 0 ≤ C.box.lowerSeed := Int.ediv_nonneg (mul_nonneg B.1.le (by decide : 0 ≤ unit)) (by have H := B.2.2.1; omega)
    have hr : 0 < decode (lineEntry j).1.radius := by rw [scalar.radius_eq]; norm_num
    have hp := peak_sound C.seed _ hr rfl C.upper (by rw [scalar.extraCurve_eq]; decide) C.extra C.local_cost
    have E := box_enclosures C.seed hr C.contains B.2.2.1 hp C.seed_arc
    apply seed_overlap_bound hf hint hnn hi floor j hz C.seed (by rw [scalar.radius_eq]; norm_num) _ ha E.lower E.variance p hin
    have H : (ρ:ℝ) ≤ 1500000000000 := by norm_num [unit] at small; exact_mod_cast small
    unfold decode unit; linarith
  · exact line_probe_rejection hf hint hnn hi floor j scalar hz hδ C

theorem diameter_rejection : DiameterRejection := by
  intro f hf hint hnn hi support floor j scalar hz hδ C
  have sq : 0 < mul (diameterEntry j).1.radius (diameterEntry j).1.radius :=
    of_decide_eq_true (List.all_eq_true.mp diameter_seed_square _ (show diameterEntry j ∈ diameterBranches from List.getElem_mem ..))
  constructor
  · intro index hw
    apply single_rejection hf hint hnn hi (diameter_lag_configuration support _) (Or.inl rfl) floor scalar C
      (diameter_arc_costs hf hint hnn hi support floor j scalar hz hδ C.fourier) (by norm_num) (by norm_num) (by norm_num)
      sq hδ (diameter_slope_sound j) _ index hw
    intro h; contradiction
  · exact diameter_probe_rejection hf hint hnn hi support floor j scalar hz hδ C

end DiffBases.Certificate

namespace DiffBases

theorem difference_basis_lower_bound (n : ℕ) (hn : 1 ≤ n) (A : Finset ℤ)
    (hcov : ∀ k : ℤ, 1 ≤ k → k ≤ n → ∃ a ∈ A, ∃ b ∈ A, a-b=k) :
    (9737931:ℝ)*n < 4000000*(A.card:ℝ)^2 :=
  Certificate.finite_bound_of_line_rejection Certificate.line_rejection hn hcov

theorem autocorrelation_1c_upper_bound (f : ℝ → ℝ) (hmeas : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    (hint : ∫ x, f x=1) (hf_int : Integrable f) (m : ℝ)
    (hfloor : ∀ t ∈ Icc (-1:ℝ) 1, m ≤ ∫ x, f x*f (x+t)) : m < (4000000:ℝ)/9737931 :=
  Certificate.floor_bound_of_line_rejection Certificate.line_rejection hmeas hf_int hnn hint hfloor

theorem restricted_ruler_lower_bound (n : ℕ) (hn : 1 ≤ n) (A : Finset ℤ)
    (hsub : ∀ a ∈ A, 0 ≤ a ∧ a ≤ n)
    (hcov : ∀ k : ℤ, 1 ≤ k → k ≤ n → ∃ a ∈ A, ∃ b ∈ A, a-b=k) :
    (24347:ℝ)*n < 10000*(A.card:ℝ)^2 :=
  Certificate.finite_bound_of_diameter_rejection Certificate.diameter_rejection hn hsub hcov

end DiffBases

export DiffBases (difference_basis_lower_bound autocorrelation_1c_upper_bound restricted_ruler_lower_bound)
