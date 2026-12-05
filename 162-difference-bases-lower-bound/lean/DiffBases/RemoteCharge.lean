import DiffBases.LagCost
import DiffBases.BaselineCopies

open MeasureTheory Set Real

namespace DiffBases

/-- Only residual lags close to the translated window can be charged.
A positive cosine deficit at those lags bounds their total contribution. -/
theorem remote_residual {f : ℝ → ℝ} (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x = 1) {m L η l c K δ : ℝ} (hη : 0 < η) (hK : 0 < K)
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ δ)
    (hfar : l ≤ ‖(c:AddCircle L)‖)
    (hcost : ∀ᵐ z ∂volume, excess f m z ≠ 0 → l-η ≤ ‖(z:AddCircle L)‖ → K ≤ 1-cos (trialFrequency*z)) :
    (∫ z, circleWindow L η (c:AddCircle L) z * excess f m z) ≤ δ/K := by
  let W := circleWindow L η (c:AddCircle L)
  let E := excess f m
  have he := (excess_mass hint hi m).1
  have hW : Integrable (fun z ↦ W z*E z) :=
    he.bdd_mul (translated_circleWindow_continuous _ _ _).aestronglyMeasurable
      (Filter.Eventually.of_forall (circleWindow_abs_le _ _ _))
  have hd : Integrable (fun z ↦ (1-cos (trialFrequency*z))*E z) :=
    he.bdd_mul (show AEStronglyMeasurable (fun z : ℝ ↦ 1-cos (trialFrequency*z)) by fun_prop)
      (Filter.Eventually.of_forall fun z ↦ show |1-cos (trialFrequency*z)| ≤ 2 from
        abs_le.mpr ⟨by linarith [cos_le_one (trialFrequency*z)],by linarith [neg_one_le_cos (trialFrequency*z)]⟩)
  have H := integral_mono_ae (hW.const_mul K) hd (by
    filter_upwards [hcost,excess_nonneg hnn floor] with z hz hn
    by_cases h : E z=0
    · simp [h]
    · have htest := remote_window_charge hη hK.le hfar (hz h)
      simpa only [W,E,mul_assoc] using mul_le_mul_of_nonneg_right htest hn)
  rw [integral_const_mul] at H
  exact (le_div_iff₀ hK).mpr (by rw [mul_comm]; exact H.trans hδ)

/-- The second convolution gives the far estimate used at a shell boundary
or at the beginning of a probe tail. -/
theorem far_potential {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {m L center r p ρ η e l c K δ : ℝ}
    (S : SeedState ((densityLaw f).map (centeredCoordinate L center)) r p)
    (hm : 0 ≤ m) (hρ : 0 < ρ) (hη : 0 < η) (hη1 : η ≤ 1) (hηL : η ≤ L/2)
    (hsize : ρ^2+S.variance ≤ η^2) (he : 0 < e) (hfraction : e ≤ S.mass*ρ^2/η^2)
    (n : ℕ) (hn : 2 ≤ (n:ℝ)*L) (hK : 0 < K)
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ δ)
    (hfar : l ≤ ‖(c:AddCircle L)‖)
    (hcost : ∀ᵐ z ∂volume, excess f m z ≠ 0 → l-η ≤ ‖(z:AddCircle L)‖ → K ≤ 1-cos (trialFrequency*z)) :
    (∫ x, circleWindow L ρ (c:AddCircle L) x ∂(densityLaw f).map (centeredCoordinate L center)) ≤
      (4*n*m*η/3+δ/K)/e := by
  have H := seed_convolution_charge hf hint hnn hi m L center S hρ hη hsize hfraction (c:AddCircle L)
  have A := mul_le_mul_of_nonneg_left (baseline_copies hη hη1 hηL n hn (c:AddCircle L)) hm
  have B := remote_residual hint hnn hi hη hK floor hδ hfar hcost
  exact (le_div_iff₀ he).mpr (by linarith)

end DiffBases
