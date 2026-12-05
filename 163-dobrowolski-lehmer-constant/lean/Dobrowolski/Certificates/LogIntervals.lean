import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Dobrowolski.Certificates

open Finset Real

/-- Rational enclosure for the logarithm on [1,2], with an explicit
remainder for the atanh series. -/
def logCenter (u : ℚ) (k : ℕ) : ℚ :=
  2*∑ i ∈ range k, ((u-1)/(u+1))^(2*i+1) / (2*(i:ℚ)+1)

def logError (k : ℕ) : ℚ := 9/4*(1/3:ℚ)^(2*k+1)

theorem logCenter_sound {u : ℚ} (hl : 1 ≤ u) (hu : u ≤ 2) (k : ℕ) :
    |log (u:ℝ) - (logCenter u k:ℝ)| ≤ logError k := by
  let v : ℝ := ((u:ℝ)-1)/(u+1)
  have hlo : (1:ℝ) ≤ u := by exact_mod_cast hl
  have hup : (u:ℝ) ≤ 2 := by exact_mod_cast hu
  have hden : 0 < (u:ℝ)+1 := by linarith
  have hv : 0 ≤ v := div_nonneg (by linarith) hden.le
  have hv' : v ≤ 1/3 := by apply (div_le_iff₀ hden).mpr; linarith
  have ha : |v| < 1 := by rw [abs_of_nonneg hv]; linarith
  have he : (1+v)/(1-v) = u := by
    apply (div_eq_iff (by linarith : 1-v ≠ 0)).mpr
    dsimp [v]
    field_simp
    ring
  have ht := sum_range_sub_log_div_le ha k
  rw [he,abs_of_nonneg hv] at ht
  have hcon : (logCenter u k:ℝ) = 2*∑ i ∈ range k, v^(2*i+1)/(2*(i:ℝ)+1) := by
    push_cast [logCenter,v]
    rfl
  have hd : 8/9 ≤ 1-v^2 := by nlinarith [sq_nonneg v,mul_nonneg (sub_nonneg.mpr hv') (by linarith : 0 ≤ 1/3+v)]
  have he' : v^(2*k+1)/(1-v^2) ≤ (1/3:ℝ)^(2*k+1)/(8/9) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ hv hv' _) (by norm_num) hd
  rw [hcon, show log (u:ℝ) - 2*∑ i ∈ range k, v^(2*i+1)/(2*(i:ℝ)+1) =
    2*(1/2*log (u:ℝ)-∑ i ∈ range k, v^(2*i+1)/(2*(i:ℝ)+1)) by ring,abs_mul]
  have hh := ht.trans he'
  push_cast [logError]
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

/-- Range reduction by a power of two, directed independently at each
end of the log interval. -/
theorem reduced_log_interval {x u : ℚ} {e k : ℕ} (h : x = 2^e*u) (hl : 1 ≤ u) (hu : u ≤ 2) :
    ((e:ℚ)*0.6931471803 + logCenter u k - logError k : ℚ) ≤ log (x:ℝ) ∧
    log (x:ℝ) ≤ ((e:ℚ)*0.6931471808 + logCenter u k + logError k : ℚ) := by
  have hc := abs_le.mp (logCenter_sound hl hu k)
  have hp : (0:ℝ)<u := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hl)
  rw [h]
  push_cast
  rw [log_mul (by positivity) hp.ne',log_pow]
  constructor
  · linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) e)]
  · linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) e)]

end Dobrowolski.Certificates
