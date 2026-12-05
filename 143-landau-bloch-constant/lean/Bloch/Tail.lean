import Bloch.Coefficients
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Normed

open Set Metric Complex Finset

namespace Bloch

/-- Uniform target and point-row truncation error. It accounts for every Taylor
coefficient beyond the chosen cutoff and holds at any angle on the circle. -/
theorem logarithmic_tail {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (g z).re ≤ -Real.log (1-‖z‖^2))
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {z : ℂ} (hz : ‖z‖ < s) (N : ℕ) :
    ‖g z - ∑ k ∈ range (N+1), coefficient g k * z^k‖ ≤
      (2 * (-Real.log (1-s^2))) * (‖z‖/s)^(N+1) / (1-‖z‖/s) := by
  let q := 2 * (-Real.log (1-s^2))
  let t := ‖z‖/s
  let term (i : ℕ) := coefficient g i * z^i
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hs.le
  have ht1 : t < 1 := (div_lt_one₀ hs).mpr hz
  have hseries : HasSum term (g z) := by
    simpa [term, coefficient, sub_zero, div_eq_mul_inv, smul_eq_mul, mul_assoc, mul_comm,
      mul_left_comm] using Complex.hasSum_taylorSeries_on_ball hd (mem_ball_zero_iff.mpr (hz.trans hs1))
  have hsgeom := hasSum_geometric_of_lt_one ht0 ht1
  have hp := hsgeom.mul_left (q*t^(N+1))
  have hle (i : ℕ) : ‖term (i + (N+1))‖ ≤ (q*t^(N+1))*t^i := by
    let k := i+(N+1)
    have hc := logarithmic_coefficient_bound hd h0 hb hs.le hs1 (n := k) (by dsimp [k]; omega)
    have ht : ‖z‖^k = s^k*t^k := by
      rw [← mul_pow, show s*t = ‖z‖ by dsimp [t]; field_simp]
    change ‖coefficient g k * z^k‖ ≤ _
    rw [norm_mul, norm_pow, ht, ← mul_assoc]
    calc
      _ ≤ q*t^k := mul_le_mul_of_nonneg_right hc (pow_nonneg ht0 _)
      _ = _ := by dsimp [k]; rw [pow_add]; ring
  have hns := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hp.summable
  have hsum := hseries.summable.sum_add_tsum_nat_add (N+1)
  have he : g z - ∑ k ∈ range (N+1), term k = ∑' i, term (i+(N+1)) := by
    rw [← hseries.tsum_eq, ← hsum]
    abel
  change ‖g z - ∑ k ∈ range (N+1), term k‖ ≤ q*t^(N+1)/(1-t)
  rw [he]
  calc
    _ ≤ ∑' i, ‖term (i+(N+1))‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' i, (q*t^(N+1))*t^i := hns.tsum_le_tsum hle hp.summable
    _ = _ := by rw [hp.tsum_eq]; ring

end Bloch
