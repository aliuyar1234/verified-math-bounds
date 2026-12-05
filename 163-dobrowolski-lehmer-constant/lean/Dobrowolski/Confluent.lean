import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin

namespace Dobrowolski

open Finset Polynomial Matrix

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

def previousCount (x : Fin n → K) (i j : Fin n) : ℕ :=
  ((Iio j).filter (fun k => x k = x i)).card

private noncomputable def newtonPolynomial (x : Fin n → K) (j : Fin n) : Polynomial K :=
  ∏ k ∈ Iio j, (X - C (x k))

omit [DecidableEq K] in
private theorem newton_degree (x : Fin n → K) (j : Fin n) :
    (newtonPolynomial x j).natDegree = j := by
  simp [newtonPolynomial, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C (x k))]

private theorem newton_translate (x : Fin n → K) (i j : Fin n) :
    taylor (x i) (newtonPolynomial x j) = X^(previousCount x i j) *
      ∏ k ∈ (Iio j).filter (fun k => x k ≠ x i), (X + C (x i) - C (x k)) := by
  change (taylorAlgHom (x i)) (∏ k ∈ Iio j, (X - C (x k))) = _
  rw [map_prod]
  simp only [map_sub, taylorAlgHom_apply, taylor_X, taylor_C]
  rw [← prod_filter_mul_prod_filter_not (s := Iio j) (p := fun k => x k = x i)]
  congr 1
  calc _ = ∏ _k ∈ (Iio j).filter (fun k => x k = x i), (X : Polynomial K) := by
              apply prod_congr rfl
              intro k hk
              rw [(mem_filter.mp hk).2]
              simp
       _ = _ := by simp [previousCount]

/-- Row i evaluates the divided derivative at the node x i. Its order is the
number of earlier occurrences of that same node. Columns are monomials. -/
noncomputable def confluentMatrix (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => ((taylor (x i)) (X^(j : ℕ))).coeff (previousCount x i i)

theorem confluentMatrix_entry (x : Fin n → K) (i j : Fin n) :
    confluentMatrix x i j =
      ((j : ℕ).choose (previousCount x i i) : K) * x i ^ ((j : ℕ) - previousCount x i i) := by
  simp only [confluentMatrix, Matrix.of_apply, taylor_coeff]
  simp [X_pow_eq_monomial, eval_monomial]


theorem det_confluentMatrix (x : Fin n → K) :
    (confluentMatrix x).det =
      ∏ i, ∏ k ∈ (Iio i).filter (fun k => x k ≠ x i), (x i - x k) := by
  let N := newtonPolynomial x
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => (N j).coeff i
  have detB : B.det = 1 := Matrix.det_matrixOfPolynomials N (newton_degree x)
    (fun j => monic_prod_of_monic _ _ (fun k _ => monic_X_sub_C (x k)))
  let E : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => (taylor (x i) (N j)).coeff (previousCount x i i)
  have heq : E = confluentMatrix x * B := by
    ext i j
    have hexp : N j = ∑ k : Fin n, C ((N j).coeff k) * X^(k : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => C ((N j).coeff k) * X^k)]
      exact (N j).as_sum_range_C_mul_X_pow' (by rw [newton_degree]; exact j.isLt)
    change (taylor (x i) (N j)).coeff _ = _
    conv_lhs => rw [hexp]
    rw [map_sum, finsetSum_coeff, Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    change (taylor (x i) (C _ * X^(k : ℕ))).coeff _ = _ * (N j).coeff k
    rw [taylor_mul, taylor_C, coeff_C_mul, mul_comm]
    rfl
  have htri : E.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    change (taylor (x i) (newtonPolynomial x j)).coeff _ = 0
    rw [newton_translate, coeff_X_pow_mul']
    have hlt : previousCount x i i < previousCount x i j := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ (Finset.Iio_subset_Iio hij.le)) |>.2
      exact ⟨i, by simp [hij], by simp⟩
    simp [not_le.mpr hlt]
  rw [← mul_one (confluentMatrix x).det, ← detB, ← Matrix.det_mul, ← heq,
    Matrix.det_of_isLowerTriangular E htri]
  apply prod_congr rfl
  intro i _
  change (taylor (x i) (newtonPolynomial x i)).coeff _ = _
  rw [newton_translate, coeff_X_pow_mul']
  simp [coeff_zero_eq_eval_zero, Polynomial.eval_prod]

end Dobrowolski
