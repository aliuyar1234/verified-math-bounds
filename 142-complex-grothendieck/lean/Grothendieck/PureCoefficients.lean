import Grothendieck.PureMoments
import Mathlib.RingTheory.Binomial

open Finset

namespace Grothendieck.Pure

private theorem next_choose (x : ℚ) (n : ℕ) :
    (n+1)*Ring.choose x (n+1)=Ring.choose x n*(x-n) := by
  have hh := Ring.choose_smul_choose x (n:=n+1) (k:=n) (by omega)
  simpa only [Nat.choose_succ_self_right,Nat.cast_succ,nsmul_eq_mul,Nat.add_sub_cancel_left,
    Ring.choose_one_right] using hh

private theorem halfMoment_choose (a : ℕ) :
    halfMoment a = (-1:ℚ)^a*a.factorial/2*Ring.choose (-3/2:ℚ) a := by
  induction a with
  | zero => norm_num [halfMoment,Ring.choose_zero_right,Nat.doubleFactorial]
  | succ a ih =>
    have hs : halfMoment (a+1) = ((2*a+3:ℚ)/2)*halfMoment a := by
      unfold halfMoment
      rw [show 2*(a+1)+1=(2*a+1)+2 by omega,Nat.doubleFactorial_add_two,pow_succ (2:ℚ) (a+1)]
      push_cast; ring
    rw [hs,ih,pow_succ (-1:ℚ),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    linear_combination ((-1:ℚ)^a*a.factorial/2)*next_choose (-3/2:ℚ) a

/-- Ratio of the middle binomial coefficient to the sum of its whole row. -/
def centralRatio : ℕ → ℚ
  | 0 => 1
  | n+1 => ((2*n+1)/(2*n+2):ℚ)*centralRatio n

private theorem centralRatio_choose (a : ℕ) : centralRatio a = Ring.choose ((a:ℚ)-1/2) a := by
  induction a with
  | zero => simp [centralRatio]
  | succ a ih =>
    have hh := Ring.choose_add_smul_choose ((a:ℚ)-1/2) a 1
    simp only [Nat.choose_one_right,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Ring.choose_one_right] at hh
    rw [centralRatio,ih,Nat.cast_succ]
    rw [show (a:ℚ)+1-1/2=a-1/2+1 by ring]
    rw [div_mul_eq_mul_div,div_eq_iff (show (2*(a:ℚ)+2)≠0 by positivity)]
    linear_combination -2*hh

theorem phaseWick_closed (a : ℕ) :
    phaseWick a (a+1)=(-1:ℚ)^a*a.factorial/2*centralRatio a := by
  rw [centralRatio_choose,show (a:ℚ)-1/2=(a+1:ℕ)+(-3/2:ℚ) by push_cast; ring,
    Ring.add_choose_eq a (Commute.all _ _),Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
  unfold phaseWick
  rw [min_eq_left (by omega)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k≤a := by simpa using hk
  have hc : (a.choose k:ℚ)*k.factorial*(a-k).factorial=a.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  rw [ite_eq_left (by omega),halfMoment_choose,Ring.choose_natCast]
  simp only [wickWeight,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [← hc]
  have hpow : (-1:ℚ)^k*(-1:ℚ)^(a-k)=(-1:ℚ)^a := by rw [← pow_add]; congr 1; omega
  linear_combination (a.choose k : ℚ)*((a+1).choose k : ℚ)*k.factorial*(a-k).factorial*
    Ring.choose (-3/2:ℚ) (a-k)/2*hpow

theorem phaseWick_off {a b : ℕ} (h : b≠a+1) : phaseWick a b=0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k≤min a b := by simpa using hk
  have := min_le_left a b
  have := min_le_right a b
  rw [ite_eq_right (by omega),mul_zero]

theorem plainWick_closed (a b : ℕ) : plainWick a b = if a=0 ∧ b=0 then 1 else 0 := by
  by_cases hab : a=b
  · subst b
    have hh := add_pow (-1:ℤ) 1 a
    simp only [one_pow,mul_one,neg_add_cancel] at hh
    have he : plainWick a a = a.factorial*(∑ k ∈ range (a+1), (-1:ℤ)^k*a.choose k) := by
      simp only [plainWick,min_self,ite_true,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ a := by simpa using hk
      have hc : (a.choose k:ℤ)*k.factorial*(a-k).factorial=a.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
      rw [← hc]
      unfold wickWeight
      ring
    rw [he,← hh]
    by_cases hz : a=0 <;> simp [hz]
  · rw [ite_eq_right (by omega)]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k≤min a b := by simpa using hk
    have := min_le_left a b
    have := min_le_right a b
    rw [ite_eq_right (by omega),mul_zero]

end Grothendieck.Pure
