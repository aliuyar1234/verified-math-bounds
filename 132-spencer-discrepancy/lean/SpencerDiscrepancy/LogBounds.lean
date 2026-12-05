import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Rational bounds for the logarithms used at the terminal probability endpoints. -/

namespace SpencerDiscrepancy.LogBounds

open Finset

noncomputable section

def poly (t : ℝ) : ℝ := 2*∑ i ∈ range 14, t^(2*i+1)/(2*(i:ℝ)+1)
def ratio (x : ℝ) := (x-1)/(x+1)
def err (t : ℝ) := 2*t^29/(1-t^2)

theorem reduced (x : ℝ) (hx : 1 ≤ x) :
    poly (ratio x) ≤ Real.log x ∧ Real.log x ≤ poly (ratio x)+err (ratio x) := by
  let t := ratio x
  have hx' : 0 < x+1 := by linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hx'.le
  have ht' : t < 1 := (div_lt_one hx').mpr (by linarith)
  have he : (1+t)/(1-t) = x := by
    have hn : 1-t ≠ 0 := (sub_pos.mpr ht').ne'
    rw [div_eq_iff hn]
    dsimp [t,ratio]
    field_simp
    ring
  have hl := Real.sum_range_le_log_div ht ht' 14
  have hu := Real.log_div_le_sum_range_add ht ht' 14
  rw [he] at hl hu
  norm_num only [Nat.reduceAdd,Nat.reduceMul] at hu
  change 2*(∑ i ∈ range 14, t^(2*i+1)/(2*(i:ℝ)+1)) ≤ _ ∧
    _ ≤ 2*(∑ i ∈ range 14, t^(2*i+1)/(2*(i:ℝ)+1)) + 2*t^29/(1-t^2)
  constructor
  · linarith only [hl]
  · linear_combination 2*hu

theorem log_two : (6931471805599/10000000000000 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ 6931471805601/10000000000000 := by
  have h := reduced 2 (by norm_num)
  constructor
  · apply le_trans _ h.1; norm_num [poly,ratio,sum_range_succ]
  · apply h.2.trans; norm_num [poly,ratio,err,sum_range_succ]

theorem scaled {x m : ℝ} (k : ℕ) (hm : 1 ≤ m) (he : x=2^k*m) :
    k*(6931471805599/10000000000000 : ℝ)+poly (ratio m) ≤ Real.log x ∧
    Real.log x ≤ k*(6931471805601/10000000000000 : ℝ)+poly (ratio m)+err (ratio m) := by
  have hm' : 0 < m := by linarith
  rw [he, Real.log_mul (by positivity) hm'.ne',Real.log_pow]
  have hl := mul_le_mul_of_nonneg_left log_two.1 (Nat.cast_nonneg (α := ℝ) k)
  have hu := mul_le_mul_of_nonneg_left log_two.2 (Nat.cast_nonneg (α := ℝ) k)
  have hr := reduced m hm
  constructor <;> linarith [hr.1,hr.2]

end
end SpencerDiscrepancy.LogBounds
