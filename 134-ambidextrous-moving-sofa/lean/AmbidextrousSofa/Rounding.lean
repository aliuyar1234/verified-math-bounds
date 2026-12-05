import AmbidextrousSofa.IntegerDual
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

namespace AmbidextrousSofa.IntegerDual

abbrev RationalTerms := List (Key × ℚ)

noncomputable def rationalEval (x : Key → ℝ) : RationalTerms → ℝ
  | [] => 0
  | (k, a) :: t => (a : ℝ) * x k + rationalEval x t

def floorTerms (scale : ℕ) (ts : RationalTerms) : Terms :=
  ts.map fun (k, a) => (k, ⌊(scale : ℚ) * a⌋)

def allowance (scale : ℕ) : RationalTerms → Int
  | [] => 0
  | (_, a) :: ts =>
    (if (⌊(scale : ℚ) * a⌋ : ℚ) = (scale : ℚ) * a then 0 else 2) + allowance scale ts

private theorem floor_cast_le (r : ℚ) : (⌊r⌋ : ℝ) ≤ (r : ℝ) := by
  exact_mod_cast Int.floor_le r

private theorem cast_le_ceil (r : ℚ) : (r : ℝ) ≤ (⌈r⌉ : ℝ) := by
  exact_mod_cast Int.le_ceil r

theorem floorTerms_nonneg_box (scale : ℕ) (ts : RationalTerms) (x : Key → ℝ)
    (hx : ∀ k, 0 ≤ x k) :
    eval x (floorTerms scale ts) ≤ (scale : ℝ) * rationalEval x ts := by
  induction ts with
  | nil => simp [eval, rationalEval, floorTerms]
  | cons t ts ih =>
    rcases t with ⟨k, a⟩
    have h := mul_le_mul_of_nonneg_right (floor_cast_le ((scale : ℚ)*a)) (hx k)
    push_cast at h
    change (⌊(scale : ℚ)*a⌋ : ℝ) * x k + eval x (floorTerms scale ts) ≤
      scale * ((a : ℝ) * x k + rationalEval x ts)
    linarith only [h, ih]

theorem floorTerms_signed_box (scale : ℕ) (ts : RationalTerms) (x : Key → ℝ)
    (hx : ∀ k, -2 ≤ x k) :
    eval x (floorTerms scale ts) ≤ (scale : ℝ) * rationalEval x ts + allowance scale ts := by
  induction ts with
  | nil => simp [eval, rationalEval, floorTerms, allowance]
  | cons t ts ih =>
    rcases t with ⟨k, a⟩
    let r := (scale : ℚ)*a
    have hlo := floor_cast_le r
    have hhi : (r : ℝ) < (⌊r⌋ : ℝ)+1 := by exact_mod_cast Int.lt_floor_add_one r
    have hr : (r : ℝ) = (scale : ℝ)*(a : ℝ) := by simp [r]
    have h := mul_nonneg (sub_nonneg.mpr hlo) (by linarith [hx k] : 0 ≤ x k+2)
    change (⌊r⌋ : ℝ) * x k + eval x (floorTerms scale ts) ≤
      scale * ((a : ℝ)*x k + rationalEval x ts) +
      (( (if (⌊r⌋ : ℚ) = r then 0 else 2) + allowance scale ts : ℤ) : ℝ)
    split
    · rename_i he
      have hh : (⌊r⌋ : ℝ) = (r : ℝ) := by exact_mod_cast he
      push_cast
      rw [hh, hr]
      linarith only [ih]
    · push_cast
      rw [hr] at h hhi
      linarith only [ih, h, hhi]

theorem rounded_row_nonneg (scale : ℕ) (ts : RationalTerms) (b : ℚ) (x : Key → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hrow : rationalEval x ts ≤ (b : ℝ)) :
    eval x (floorTerms scale ts) ≤ (⌈(scale : ℚ)*b⌉ : ℝ) := by
  refine (floorTerms_nonneg_box scale ts x hx).trans ?_
  refine (mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg scale)).trans ?_
  simpa using cast_le_ceil ((scale : ℚ)*b)

theorem rounded_row_signed (scale : ℕ) (ts : RationalTerms) (b : ℚ) (x : Key → ℝ)
    (hx : ∀ k, -2 ≤ x k) (hrow : rationalEval x ts ≤ (b : ℝ)) :
    eval x (floorTerms scale ts) ≤ ((⌈(scale : ℚ)*b⌉ + allowance scale ts : ℤ) : ℝ) := by
  rw [Int.cast_add]
  apply (floorTerms_signed_box scale ts x hx).trans
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg scale)).trans ?_
  simpa using cast_le_ceil ((scale : ℚ)*b)

end AmbidextrousSofa.IntegerDual
