import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Dobrowolski

open Finset Matrix
open scoped MatrixOrder ComplexOrder

private theorem det_le_one_of_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hg : G.PosSemidef) (ht : G.trace = Fintype.card ι) :
    ‖G.det‖ ≤ 1 := by
  let e := hg.isHermitian.eigenvalues
  have hn (i : ι) : 0 ≤ e i := hg.eigenvalues_nonneg i
  have hsum : ∑ i, e i = (Fintype.card ι:ℝ) := by
    rw [hg.isHermitian.trace_eq_sum_eigenvalues] at ht
    change (∑ i, (e i : ℂ)) = (Fintype.card ι : ℂ) at ht
    simpa only [Complex.re_sum,Complex.ofReal_re,Complex.natCast_re] using congrArg Complex.re ht
  have he : ‖G.det‖ = ∏ i, e i := by
    rw [hg.isHermitian.det_eq_prod_eigenvalues,norm_prod]
    exact prod_congr rfl fun i _ => (Complex.norm_real _).trans (abs_of_nonneg (hn i))
  rw [he]
  by_cases hp : ∀ i, 0 < e i
  · rw [← Real.log_le_log_iff (prod_pos (fun i _ => hp i)) one_pos,Real.log_prod (fun i _ => (hp i).ne'),
      Real.log_one]
    calc _ ≤ ∑ i, (e i-1) := sum_le_sum (fun i _ => Real.log_le_sub_one_of_pos (hp i))
         _ = 0 := by simp [sum_sub_distrib,hsum]
  · obtain ⟨i,hi⟩ := not_forall.mp hp
    rw [prod_eq_zero (mem_univ i) (le_antisymm (le_of_not_gt hi) (hn i))]
    norm_num

private theorem normalize_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosDef) : ∃ T : Matrix ι ι ℂ, Tᴴ*A*T = 1 := by
  let S := CFC.sqrt A
  have hs : S*S = A := by simpa only [S,← sq] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hherm : Sᴴ = S := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hu : IsUnit S.det := by
    have := (isUnit_iff_isUnit_det A).mp hA.isUnit
    rw [← hs,det_mul] at this
    exact isUnit_of_mul_isUnit_left this
  refine ⟨S⁻¹,?_⟩
  rw [conjTranspose_nonsing_inv,hherm,← hs,← Matrix.mul_assoc S⁻¹ S,
    nonsing_inv_mul _ hu,one_mul,mul_nonsing_inv _ hu]

/-- Fischer's determinant inequality for two principal blocks of a
positive semidefinite complex matrix. Repeated application bounds the
full determinant by the product of the volumes of its node blocks. -/
theorem fischer_blocks {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (h : (fromBlocks A B C D).PosSemidef) :
    ‖(fromBlocks A B C D).det‖ ≤ ‖A.det‖*‖D.det‖ := by
  classical
  let M := fromBlocks A B C D
  by_cases hz : M.det = 0
  · change ‖M.det‖ ≤ _
    rw [hz,norm_zero]
    positivity
  have hp := h.posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hz))
  have ha : A.PosDef := hp.submatrix (Sum.inl_injective (β := κ))
  have hd : D.PosDef := hp.submatrix (Sum.inr_injective (α := ι))
  obtain ⟨T,ht⟩ := normalize_block A ha
  obtain ⟨U,hu⟩ := normalize_block D hd
  let S := fromBlocks T 0 0 U
  have hm : (Sᴴ*M*S).trace = Fintype.card (ι ⊕ κ) := by
    simp [S,M,fromBlocks_conjTranspose,fromBlocks_multiply,ht,hu,Matrix.trace,
      Fintype.sum_sum_type]
  have hdet := det_le_one_of_trace _ (h.conjTranspose_mul_mul_same S) hm
  let V := fromBlocks A (0 : Matrix ι κ ℂ) 0 D
  have hV : Sᴴ*V*S = 1 := by
    simp [S,V,fromBlocks_conjTranspose,fromBlocks_multiply,ht,hu,fromBlocks_one]
  have hdet' := congrArg (fun X : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ => ‖X.det‖) hV
  simp only [det_mul,det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at hdet hdet'
  have hn : 0 < ‖S.det‖ := by
    by_contra! hzero
    have he := le_antisymm hzero (norm_nonneg S.det)
    simp [he] at hdet'
  have hh : ‖M.det‖ ≤ ‖V.det‖ := by
    have he := hdet.trans_eq hdet'.symm
    exact (mul_le_mul_iff_right₀ hn).mp ((mul_le_mul_iff_left₀ hn).mp he)
  simpa only [M,V,det_fromBlocks_zero₂₁,norm_mul] using hh

end Dobrowolski
