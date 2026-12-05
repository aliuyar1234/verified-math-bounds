import DiffBases.ResidualCharge
import DiffBases.BaselineCopies

open MeasureTheory Set Real

namespace DiffBases

noncomputable def potential (μ : Measure ℝ) (L t z : ℝ) : ℝ := ∫ y, circleWindow L t (z:AddCircle L) y ∂μ

theorem potential_integrable (μ τ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure τ] (L t : ℝ) :
    Integrable (potential μ L t) τ := by
  let W (p : ℝ×ℝ) := circleWindow L t (p.1:AddCircle L) p.2
  have H : Integrable W (τ.prod μ) := (integrable_const (1:ℝ)).mono'
    (by dsimp [W,circleWindow,window]; fun_prop) (Filter.Eventually.of_forall fun _ ↦ circleWindow_abs_le _ _ _ _)
  exact H.integral_prod_left

theorem centered_mean_split {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) (m L c : ℝ) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hL : 1+t ≤ L) (B : Set ℝ) (hB : MeasurableSet B) :
    let ν := (densityLaw f).map (centeredCoordinate L c)
    1-2*m+4*m*t/3 = (∫ x in B, potential ν L t x ∂ν)+(∫ x in Bᶜ, potential ν L t x ∂ν)+
      ∫ z, (1-circleWindow L t 0 z)*excess f m z := by
  let μ := densityLaw f
  let ν := μ.map (centeredCoordinate L c)
  let W := circleWindow L t 0
  let E := excess f m
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L c).aemeasurable).mpr inferInstance
  have H := translated_difference_balance hf hint hnn hi m L t c 0
  have eq (x y : ℝ) : circleWindow L t 0 (x-y)=circleWindow L t (x:AddCircle L) y := by
    simp [circleWindow,norm_sub_rev]
  simp_rw [eq] at H
  rw [baseline_window_integral ht ht1 hL] at H
  obtain ⟨hE,hm⟩ := excess_mass hint hi m
  have hWE := hE.bdd_mul (translated_circleWindow_continuous L t 0).aestronglyMeasurable
    (Filter.Eventually.of_forall (circleWindow_abs_le L t 0))
  change (∫ x, potential ν L t x ∂ν)=m*(4*t/3)+(∫ z, W z*E z) at H
  have heq (z : ℝ) : (1-W z)*E z=E z-W z*E z := by ring
  change _ = _ + ∫ z, (1-W z)*E z
  simp_rw [heq]
  rw [integral_sub hE hWE,integral_add_compl hB (potential_integrable ν ν L t)]
  change (∫ z, E z)=1-2*m at hm
  linarith

/-- An upper bound for the outer baseline and the pointwise residual
coefficient leave only the inner part of the mean integral to estimate. -/
theorem outer_payment {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {m L c r p t ρ e C δ : ℝ}
    (S : SeedState ((densityLaw f).map (centeredCoordinate L c)) r p)
    (ht : 0 < t) (ht1 : t ≤ 1) (hL : 1+t ≤ L) (hρ : 0 < ρ) (hs : t^2+S.variance ≤ ρ^2)
    (he : 0 < e) (hfraction : e ≤ S.mass*t^2/ρ^2) (hC : 0 ≤ C) (B : Set ℝ) (hB : MeasurableSet B)
    (H : ℝ → ℝ) (hintH : IntegrableOn H Bᶜ ((densityLaw f).map (centeredCoordinate L c)))
    (base : ∀ᵐ (y : ℝ) ∂((densityLaw f).map (centeredCoordinate L c)).restrict Bᶜ,
      m*(∫ u in Icc (-1:ℝ) 1, circleWindow L ρ (y:AddCircle L) u) ≤ e*H y)
    (rate : ∀ᵐ z ∂volume,
      (1-circleWindow L t 0 z+(∫ y in Bᶜ, circleWindow L ρ (y:AddCircle L) z ∂(densityLaw f).map (centeredCoordinate L c))/e)*excess f m z ≤
        C*((1-cos (trialFrequency*z))*excess f m z))
    (budget : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ δ) :
    let ν := (densityLaw f).map (centeredCoordinate L c)
    1-2*m+4*m*t/3 ≤ (∫ x in B, potential ν L t x ∂ν)+(∫ x in Bᶜ, H x ∂ν)+C*δ := by
  let μ := densityLaw f
  let ν := μ.map (centeredCoordinate L c)
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L c).aemeasurable).mpr inferInstance
  have ho : ∀ᵐ y ∂ν.restrict Bᶜ, e*potential ν L t y ≤ e*H y+∫ z, circleWindow L ρ (y:AddCircle L) z*excess f m z := by
    filter_upwards [base] with y hy
    exact (seed_convolution_charge hf hint hnn hi m L c S ht hρ hs hfraction (y:AddCircle L)).trans
      (add_le_add hy le_rfl)
  have pay := residual_charge (ν.restrict Bᶜ) (potential_integrable ν _ L t) hintH (excess_mass hint hi m).1
    he hC ho rate budget
  have M := centered_mean_split hf hint hnn hi m L c ht ht1 hL B hB
  change 1-2*m+4*m*t/3 = (∫ x in B, potential ν L t x ∂ν)+_+_ at M
  change _ ≤ (∫ x in B, potential ν L t x ∂ν)+(∫ x in Bᶜ, H x ∂ν)+C*δ
  linarith

end DiffBases
