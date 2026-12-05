import DiffBases.SimpleLeaves
import DiffBases.Reductions

open MeasureTheory Set Real

namespace DiffBases.Certificate

/-- Only the two analytic witness families are left after the direct
inequalities. Each implication refers to the same actual seed and box. -/
def RejectAnalyticLeaves {i : Inputs} {μ : Measure ℝ} {L : ℝ} (C : Candidate i μ L) : Prop :=
  (∀ n, C.witness=.single n → False) ∧ (∀ f m, C.witness=.probe f m → False)

def LineRejection : Prop :=
  ∀ (f : ℝ → ℝ), Measurable f → Integrable f → (∀ x, 0 ≤ f x) → (∫ x, f x = 1) →
    (∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), 4000000/9737931 ≤ correlation f z) →
    ∀ j : Fin 50, ScalarBounds (lineEntry j).1 (4000000/9737931) (11/1000) 2 →
      amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (795527230409/125000000000000000) →
      (∫ z, (1-cos (trialFrequency*z))*excess f (4000000/9737931) z) ≤ decode (lineEntry j).1.deficit →
      ∀ C : Candidate (lineEntry j).1 (densityLaw f) shortPeriod, RejectAnalyticLeaves C

def DiameterRejection : Prop :=
  ∀ (f : ℝ → ℝ), Measurable f → Integrable f → (∀ x, 0 ≤ f x) → (∫ x, f x = 1) →
    Function.support f ⊆ Icc (0:ℝ) (1001/1000) →
    (∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), 10000/24347 ≤ correlation f z) →
    ∀ j : Fin 50, ScalarBounds (diameterEntry j).1 (10000/24347) (39/1000) 1 →
      amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (11949294500179/125000000000000000) →
      (∫ z, (1-cos (trialFrequency*z))*excess f (10000/24347) z) ≤ decode (diameterEntry j).1.deficit →
      ∀ C : Candidate (diameterEntry j).1 (densityLaw f) (2*shortPeriod), RejectAnalyticLeaves C

private theorem candidate_false {i : Inputs} {μ : Measure ℝ} {L : ℝ} (C : Candidate i μ L)
    (hr : 0 < decode i.radius) (hk : 0 ≤ i.extraCurve) (h : RejectAnalyticLeaves C) : False := by
  rcases C.analytic_witness hr hk with ⟨n,hn⟩ | ⟨a,b,hab⟩
  · exact h.1 n hn
  · exact h.2 a b hab

theorem floor_bound_of_line_rejection (reject : LineRejection) {f : ℝ → ℝ}
    (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    {m : ℝ} (floor : ∀ t ∈ Icc (-1:ℝ) 1, m ≤ ∫ x, f x*f (x+t)) : m < 4000000/9737931 := by
  by_contra! h
  have H := floor_ae_of_everywhere floor
  obtain ⟨j,hs,hz,hδ,⟨C⟩⟩ := line_candidate hf hint hnn hi h H
  exact candidate_false C (by rw [hs.radius_eq]; norm_num) (by rw [hs.extraCurve_eq]; decide)
    (reject f hf hint hnn hi (H.mono fun _ ht ↦ h.trans ht) j hs hz hδ C)

theorem finite_bound_of_line_rejection (reject : LineRejection) {n : ℕ} (hn : 1 ≤ n) {A : Finset ℤ}
    (cover : Covers n A) : (9737931:ℝ)*n < 4000000*(A.card:ℝ)^2 := by
  have H := basis_bound_of_density_bound (C:=9737931/4000000) (by norm_num) (by
    intro f hf hnn hi hint m hfloor
    simpa only [one_div_div] using floor_bound_of_line_rejection reject hf hint hnn hi hfloor) hn cover
  linarith

theorem finite_bound_of_diameter_rejection (reject : DiameterRejection) {n : ℕ} (hn : 1 ≤ n) {A : Finset ℤ}
    (support : ∀ a ∈ A, 0 ≤ a ∧ a ≤ n) (cover : Covers n A) :
    (24347:ℝ)*n < 10000*(A.card:ℝ)^2 := by
  apply restricted_bound_of_density_bound _ n hn A support cover
  intro f hf hnn hi hint hsupp m hfloor
  by_contra! h
  have H := floor_ae_of_everywhere hfloor
  obtain ⟨j,hs,hz,hδ,⟨C⟩⟩ := diameter_candidate hf hint hnn hi hsupp h H
  exact candidate_false C (by rw [hs.radius_eq]; norm_num) (by rw [hs.extraCurve_eq]; decide)
    (reject f hf hint hnn hi hsupp (H.mono fun _ ht ↦ h.trans ht) j hs hz hδ C)

end DiffBases.Certificate
