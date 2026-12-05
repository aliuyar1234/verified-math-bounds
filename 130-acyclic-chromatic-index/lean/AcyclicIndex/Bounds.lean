import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Order.Archimedean.Basic

namespace AcyclicIndex

theorem unbounded_multiplicity (C : ℝ) : ∃ r : Nat, C * 4^r < 5^r := by
  obtain ⟨r,h⟩ := pow_unbounded_of_one_lt C (show 1 < (5/4 : ℝ) by norm_num)
  rw [div_pow] at h
  exact ⟨r,(lt_div_iff₀ (by positivity)).mp h⟩

namespace Codegree

noncomputable def threshold (d m b : ℝ) := 2*d + b*d + m/(b*(b^2-1))

theorem unrestricted_identity {b : ℝ} (hb : 1 < b) :
    threshold 1 1 b - 4 = (b^2-b-1)^2/(b*(b^2-1)) := by
  have hp : 0 < b*(b^2-1) := mul_pos (by linarith) (by nlinarith)
  unfold threshold
  have hb0 : b ≠ 0 := by linarith
  have hs0 : b^2-1 ≠ 0 := by nlinarith
  field_simp [hb0, hs0]
  ring

theorem golden_bound {d m : ℝ} (hm : m ≤ d) :
    threshold d m Real.goldenRatio ≤ 4*d := by
  have hs := Real.goldenRatio_sq
  have hb := Real.one_lt_goldenRatio
  have hpos : 0 < Real.goldenRatio*(Real.goldenRatio^2-1) :=
    mul_pos (by linarith) (by nlinarith)
  unfold threshold
  apply le_trans (add_le_add_right (div_le_div_of_nonneg_right hm hpos.le) _)
  have hid := unrestricted_identity hb
  have heq : threshold 1 1 Real.goldenRatio = 4 := by
    have hzero : Real.goldenRatio^2 - Real.goldenRatio - 1 = 0 := by linarith
    rw [hzero] at hid
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hid
    linarith
  calc
    2*d + Real.goldenRatio*d + d/(Real.goldenRatio*(Real.goldenRatio^2-1)) =
        d * threshold 1 1 Real.goldenRatio := by unfold threshold; ring
    _ ≤ 4*d := by rw [heq, mul_comm]

theorem restricted_bound {d m : ℝ} (hm : m ≤ d/5) :
    threshold d m (4/3) ≤ (1481/420)*d := by
  unfold threshold
  norm_num
  linarith

theorem rounded_restricted_bound {d : ℝ} (hd : 0 < d) :
    (⌈(1481/420)*d⌉ : ℝ) < (3527/1000)*d+1 := by
  have h := Int.ceil_lt_add_one ((1481/420)*d)
  linarith

end Codegree
end AcyclicIndex
