import Polya.DualCalc
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

open Matrix

namespace Polya.Dual

/-- All columns are padded by zeros to the same length. -/
theorem columnDot_eq_sum {N : ℕ} (a b : List Int) (ha : a.length ≤ N) :
    columnDot a b = ∑ r ∈ Finset.range N, lookup 0 a r * lookup 0 b r := by
  induction N generalizing a b with
  | zero =>
    have h : a = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h,columnDot]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    cases a with
    | nil => simp [columnDot,lookup]
    | cons x xs =>
      cases b with
      | nil => simp [columnDot,lookup]
      | cons y ys =>
        simp only [columnDot,lookup]
        rw [ih xs ys (by simpa using ha)]
        ring

/-- Pairing an exact row-square multiplier with any real positive matrix is
nonnegative, including non-square factors and rank-deficient cases. -/
theorem integer_gram_pair_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (hA : A.PosSemidef) (cols : ι → List Int) (N : ℕ)
    (hN : ∀ i, (cols i).length ≤ N) :
    0 ≤ ∑ i, ∑ j, (columnDot (cols i) (cols j):ℝ)*A i j := by
  have H (r : ℕ) : 0 ≤ ∑ i, ∑ j,
      (((lookup (0:Int) (cols i) r : Int):ℝ)*((lookup (0:Int) (cols j) r : Int):ℝ))*A i j := by
    have h := hA.dotProduct_mulVec_nonneg (fun i => ((lookup (0:Int) (cols i) r : Int):ℝ))
    simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using h
  simp_rw [columnDot_eq_sum _ _ (hN _), Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  have eqv :
      (∑ i, ∑ j, ∑ r ∈ Finset.range N, (↑(lookup 0 (cols i) r) * ↑(lookup 0 (cols j) r)) * A i j) =
      ∑ r ∈ Finset.range N, ∑ i, ∑ j, (↑(lookup 0 (cols i) r) * ↑(lookup 0 (cols j) r)) * A i j := by
    calc
      _ = ∑ i, ∑ r ∈ Finset.range N, ∑ j, (↑(lookup (0:Int) (cols i) r) *
          ↑(lookup (0:Int) (cols j) r)) * A i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [eqv]
  exact Finset.sum_nonneg fun r _ => H r

end Polya.Dual

