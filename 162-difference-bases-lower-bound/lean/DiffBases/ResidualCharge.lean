import DiffBases.ConvolutionCharge

open MeasureTheory Set Real

namespace DiffBases

/-- Integrating the convolution over outer sites exchanges the order of the
outer-site and residual-lag integrals. One frequency budget then pays for
both window loss and spill. -/
theorem residual_charge (τ : Measure ℝ) [IsFiniteMeasure τ] {P H E : ℝ → ℝ}
    (hP : Integrable P τ) (hH : Integrable H τ) (hE : Integrable E) {L t ρ e C w δ : ℝ}
    (he : 0 < e) (hC : 0 ≤ C)
    (houter : ∀ᵐ y ∂τ, e*P y ≤ e*H y + ∫ z, circleWindow L ρ (y:AddCircle L) z * E z)
    (hcharge : ∀ᵐ z ∂volume,
      (1-circleWindow L t 0 z + (∫ y, circleWindow L ρ (y:AddCircle L) z ∂τ)/e)*E z ≤ C*((1-cos (w*z))*E z))
    (hbudget : (∫ z, (1-cos (w*z))*E z) ≤ δ) :
    (∫ y, P y ∂τ) + (∫ z, (1-circleWindow L t 0 z)*E z) ≤ (∫ y, H y ∂τ) + C*δ := by
  let W (p : ℝ×ℝ) := circleWindow L ρ (p.1:AddCircle L) p.2
  let G (p : ℝ×ℝ) := W p*E p.2
  have hw : Continuous W := by unfold W circleWindow window; fun_prop
  have hW (p : ℝ×ℝ) : ‖W p‖ ≤ 1 := circleWindow_abs_le _ _ _ _
  have hG : Integrable G (τ.prod volume) := (hE.comp_snd τ).bdd_mul hw.aestronglyMeasurable (Filter.Eventually.of_forall hW)
  have ho := integral_mono_ae (hP.const_mul e) ((hH.const_mul e).add hG.integral_prod_left) houter
  simp only [Pi.add_apply] at ho
  rw [integral_add (hH.const_mul e) hG.integral_prod_left,integral_const_mul,integral_const_mul,
    ← integral_prod G hG,integral_prod_symm G hG] at ho
  let spill (z : ℝ) := (∫ y, W (y,z) ∂τ)*E z
  have eqspill (z : ℝ) : (∫ y, G (y,z) ∂τ)=spill z := integral_mul_const (μ:=τ) (E z) (fun y ↦ W (y,z))
  simp_rw [eqspill] at ho
  have hspill : Integrable spill := hG.integral_prod_right.congr (Filter.Eventually.of_forall eqspill)
  have hloss : Integrable (fun z : ℝ ↦ (1-circleWindow L t 0 z)*E z) :=
    hE.bdd_mul ((continuous_const.sub (translated_circleWindow_continuous L t 0)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun z ↦ show ‖1-circleWindow L t 0 z‖ ≤ 2 from
        (norm_sub_le _ _).trans (by have h := circleWindow_abs_le L t 0 z; norm_num at *; linarith)))
  have hcost : Integrable (fun z : ℝ ↦ (1-cos (w*z))*E z) := hE.bdd_mul
    (show AEStronglyMeasurable (fun z : ℝ ↦ 1-cos (w*z)) by fun_prop)
    (Filter.Eventually.of_forall fun z ↦ show |1-cos (w*z)| ≤ 2 from
      abs_le.mpr ⟨by linarith [cos_le_one (w*z)],by linarith [neg_one_le_cos (w*z)]⟩)
  have hh := integral_mono_ae (hloss.add (hspill.div_const e)) (hcost.const_mul C) (by
    filter_upwards [hcharge] with z hz
    change (1-circleWindow L t 0 z)*E z + spill z/e ≤ _
    change (1-circleWindow L t 0 z+(∫ y, W (y,z) ∂τ)/e)*E z ≤ _ at hz
    simpa only [spill,add_mul,div_mul_eq_mul_div] using hz)
  simp only [Pi.add_apply] at hh
  rw [integral_add hloss (hspill.div_const e),integral_div,integral_const_mul] at hh
  have ho' : (∫ y, P y ∂τ)-(∫ y, H y ∂τ) ≤ (∫ z, spill z)/e := (le_div_iff₀ he).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left hbudget hC]

end DiffBases
