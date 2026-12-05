import Grothendieck.Transfer
import Grothendieck.Cell

namespace Grothendieck

private theorem circle_cancel (a : Circle) : (a : ℂ)*star (a : ℂ) = 1 := by
  change (a : ℂ)* (starRingEnd ℂ) (a : ℂ) = 1
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero a)]

theorem grade_charge (a : Circle) (k : ℕ) (z : ℂ) :
    grade k ((a : ℂ)*z) = a*grade k z := by
  have he : (a*z)*star ((a : ℂ)*z) = z*star z := by
    rw [star_mul]
    calc
      _ = ((a : ℂ)*star (a : ℂ))*(z*star z) := by ring
      _ = _ := by rw [circle_cancel, one_mul]
  simp only [grade, he, mul_assoc]

theorem disk_series_of_radial {K : ℂ → ℂ} {c : ℕ → ℂ} {l : ℝ}
    (hc : ∀ (a : Circle) z, K (a*z) = a*K z)
    (hs : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      HasSum (fun k => c k*(r : ℂ)^(2*k+3)) (K r-(l : ℂ)*r)) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun k => c k * grade (k+1) z) (K z-(l : ℂ)*z) := by
  intro z hz
  have hrad {r : ℝ} (k : ℕ) : grade (k+1) (r : ℂ) = (r : ℂ)^(2*k+3) := by
    change (r : ℂ)*((r : ℂ)*(starRingEnd ℂ) (r : ℂ))^(k+1) = _
    rw [Complex.conj_ofReal, ← sq, ← pow_mul, ← pow_succ']
    congr 1
  by_cases h : z=0
  · subst z
    simpa [grade] using hs 0 le_rfl zero_le_one
  let a : Circle := ⟨phase z, mem_sphere_zero_iff_norm.mpr (phase_norm_eq h)⟩
  have ha : (a : ℂ)*(‖z‖ : ℂ) = z := by
    change (z/(‖z‖ : ℂ))*(‖z‖ : ℂ) = z
    exact div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)
  have he (k : ℕ) : c k * grade (k+1) z = (a : ℂ)*(c k*(‖z‖ : ℂ)^(2*k+3)) := by
    conv_lhs => rw [← ha, grade_charge, hrad]
    ring
  simp_rw [he]
  have hid : K z-(l : ℂ)*z = a*(K (‖z‖ : ℂ)-(l : ℂ)*‖z‖) := by
    conv_lhs => rw [← ha,hc]
    ring
  rw [hid]
  exact (hs ‖z‖ (norm_nonneg _) hz).mul_left (a : ℂ)

end Grothendieck
