import Dobrowolski.Fischer

namespace Dobrowolski

open Finset Matrix
open scoped ComplexOrder

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]

private def splitIndex (l : β → ι) (s : Finset ι) (a : ι) (ha : a ∉ s) :
    {v : β // l v=a} ⊕ {v : β // l v ∈ s} ≃ {v : β // l v ∈ insert a s} where
  toFun := Sum.elim (fun v => ⟨v.val,mem_insert.mpr (Or.inl v.prop)⟩)
    (fun v => ⟨v.val,mem_insert_of_mem v.prop⟩)
  invFun v := if h : l v.val=a then Sum.inl ⟨v.val,h⟩ else
    Sum.inr ⟨v.val,(mem_insert.mp v.prop).resolve_left h⟩
  left_inv v := by
    rcases v with v | v
    · simp [v.prop]
    · have h : l v.val ≠ a := fun e => ha (e ▸ v.prop)
      simp [h]
  right_inv v := by by_cases h : l v.val = a <;> simp [h]

/-- Block Hadamard–Fischer for an arbitrary finite partition of the indices. -/
theorem fischer_partition (G : Matrix β β ℂ) (hg : G.PosSemidef) (l : β → ι) :
    ‖G.det‖ ≤ ∏ i, ‖(G.submatrix (fun v : {v : β // l v=i} => v.val) (fun v : {v : β // l v=i} => v.val)).det‖ := by
  classical
  let grp (i : ι) := (G.submatrix (fun v : {v : β // l v=i} => v.val) (fun v : {v : β // l v=i} => v.val))
  let sub (s : Finset ι) := G.submatrix (fun v : {v : β // l v ∈ s} => v.val) (fun v : {v : β // l v ∈ s} => v.val)
  have hh (s : Finset ι) : ‖(sub s).det‖ ≤ ∏ i ∈ s, ‖(grp i).det‖ := by
    induction s using Finset.induction with
    | empty =>
      have : IsEmpty {v : β // l v ∈ (∅ : Finset ι)} := ⟨fun v => notMem_empty _ v.prop⟩
      simp only [det_isEmpty,norm_one,prod_empty,le_refl]
    | insert a s ha ih =>
      let e := splitIndex l s a ha
      let g := (sub (insert a s)).submatrix e e
      have hpos : g.PosSemidef := (hg.submatrix _).submatrix e
      have hd := fischer_blocks g.toBlocks₁₁ g.toBlocks₁₂ g.toBlocks₂₁ g.toBlocks₂₂
        (by rwa [fromBlocks_toBlocks])
      rw [fromBlocks_toBlocks] at hd
      change ‖((sub (insert a s)).submatrix e e).det‖ ≤ ‖(grp a).det‖*‖(sub s).det‖ at hd
      rw [det_submatrix_equiv_self] at hd
      rw [prod_insert ha]
      exact hd.trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  have h := hh univ
  let e := Equiv.subtypeUnivEquiv (fun v : β => mem_univ (l v))
  change ‖(G.submatrix e e).det‖ ≤ _ at h
  rwa [det_submatrix_equiv_self] at h

/-- Apply the partition estimate to the actual column Gram matrices. -/
theorem gram_partition {γ : Type*} [Fintype γ] (V : Matrix γ β ℂ) (l : β → ι) :
    ‖(V.conjTranspose*V).det‖ ≤ ∏ i,
      let B := V.submatrix id (fun v : {v : β // l v=i} => v.val)
      ‖(B.conjTranspose*B).det‖ := by
  have h := fischer_partition _ (posSemidef_conjTranspose_mul_self V) l
  exact h.trans_eq (prod_congr rfl fun _ _ => rfl)

end Dobrowolski
