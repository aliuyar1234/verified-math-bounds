import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace DiffBases

/-- Eliminate a local variance from the Fourier cap and the pair moment. -/
theorem arc_mass_cap {a v U κ T : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hT : 0 ≤ T)
    (hcost : a*(1-κ*v) ≤ U) (hmoment : 2*a^2*v ≤ T) :
    a ≤ (U+Real.sqrt (U^2+2*κ*T))/2 := by
  have hd : 0 ≤ U^2+2*κ*T := by positivity
  have h := Real.sq_sqrt hd
  have hquad : (2*a-U)^2 ≤ U^2+2*κ*T := by
    nlinarith [mul_le_mul_of_nonneg_left hcost ha,mul_le_mul_of_nonneg_left hmoment hκ]
  have hsqrt := Real.sqrt_nonneg (U^2+2*κ*T)
  by_contra! hbad
  have hpos : 0 < (2*a-U)-Real.sqrt (U^2+2*κ*T) := by linarith
  nlinarith [mul_pos hpos (show 0 < (2*a-U)+Real.sqrt (U^2+2*κ*T) by linarith)]

theorem concentric_arc_cap {a v s κ U total : ℝ} (hs : 0 < 1-κ*s^2)
    (hcost : a*(1-κ*v) + (total-a)*(1-κ*s^2) ≤ U) :
    total ≤ (U-a*(1-κ*v-(1-κ*s^2)))/(1-κ*s^2) := by
  apply (le_div_iff₀ hs).mpr
  linarith only [hcost]

/-- Crossing the two affine bounds gives the old single-window estimate. -/
theorem inner_window_cap {val π A U ℓ V k h : ℝ} (hπ : π ≤ A) (hh : h ≤ ℓ)
    (hk : U < k) (h0 : 0 ≤ h) (hden : 0 < k+ℓ-U)
    (h1 : val ≤ U*π-k*(π-U)+h*(1-π))
    (h2 : val ≤ ℓ*π-V+h*(1-π)) :
    val ≤ h+(ℓ-h)*min A ((k*U+V)/(k+ℓ-U))-V := by
  have hA : val ≤ h+(ℓ-h)*A-V := by
    nlinarith [mul_le_mul_of_nonneg_left hπ (sub_nonneg.mpr hh)]
  let c := (k*U+V)/(k+ℓ-U)
  have he : c*(k+ℓ-U) = k*U+V := by dsimp [c]; field_simp
  have hc : val ≤ h+(ℓ-h)*c-V := by
    rcases le_total π c with hπc | hcπ
    · nlinarith [mul_le_mul_of_nonneg_left hπc (sub_nonneg.mpr hh)]
    · nlinarith [mul_le_mul_of_nonneg_left hcπ (show 0 ≤ k+h-U by linarith)]
  change val ≤ h+(ℓ-h)*min A c-V
  rcases le_total A c with ha | ha
  · simpa [min_eq_left ha] using hA
  · simpa [min_eq_right ha] using hc

end DiffBases
