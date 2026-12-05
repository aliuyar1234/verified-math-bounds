import Dobrowolski.BlockAssembly
import Dobrowolski.ReciprocalRadius

namespace Dobrowolski

open Finset Matrix Polynomial Real
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem count_in_group (x : Fin N → ℂ) (l : Fin N → ι)
    (h : ∀ i j, x i=x j → l i=l j) {q : ι} {a : ℕ}
    (e : Fin a ≃o {v : Fin N // l v=q}) (j : Fin a) :
    previousCount x (e j).val (e j).val =
      previousCount (fun i => x (e i).val) j j := by
  classical
  let f : Fin a ↪ Fin N := e.toEquiv.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have he : (Iio (e j).val).filter (fun k => x k=x (e j).val) =
      ((Iio j).filter (fun k => x (e k).val=x (e j).val)).map f := by
    ext k
    simp only [mem_filter,mem_Iio,mem_map]
    constructor
    · rintro ⟨hk,he⟩
      let v : {v : Fin N // l v=q} := ⟨k,(h _ _ he).trans (e j).prop⟩
      have hv : (e (e.symm v)).val=k := congrArg Subtype.val (e.apply_symm_apply v)
      exact ⟨e.symm v,⟨e.symm_apply_lt.mpr hk,by rw [hv,he]⟩,hv⟩
    · rintro ⟨u,⟨hu,hh⟩,rfl⟩
      exact ⟨e.strictMono hu,hh⟩
  unfold previousCount
  rw [he,card_map]

/-- Divide a confluent determinant into groups containing one or several
nodes. Each distinct node belongs to just one group. Within the group,
the jet orders are exactly those of its local sequence. -/
theorem confluent_grouped_upper (x : Fin N → ℂ) (l : Fin N → ι)
    (h : ∀ i j, x i=x j → l i=l j) (a : ι → ℕ)
    (e : ∀ q, Fin (a q) ≃o {v : Fin N // l v=q}) :
    ‖(confluentMatrix x).det‖^2 ≤ ∏ q,
      let B := jetBlock N (fun i => x (e q i).val)
      (B.conjTranspose*B).det.re := by
  classical
  let V := (confluentMatrix x).transpose
  have hV : ‖(V.conjTranspose*V).det‖ = ‖(confluentMatrix x).det‖^2 := by
    rw [det_mul,det_conjTranspose,norm_mul,norm_star,← sq,det_transpose]
  rw [← hV]
  apply (gram_partition V l).trans_eq
  apply prod_congr rfl
  intro q _
  let Y := {v : Fin N // l v=q}
  let A := V.submatrix id (fun v : Y => v.val)
  let B := jetBlock N (fun i => x (e q i).val)
  have he : A.submatrix id (e q) = B := by
    ext i j
    change ((taylor (x (e q j).val)) (X^i.val)).coeff (previousCount x (e q j).val (e q j).val) = _
    rw [count_in_group x l h (e q) j]
    rfl
  have hg : (A.conjTranspose*A).submatrix (e q) (e q) = B.conjTranspose*B := by
    rw [← he,conjTranspose_submatrix]
    rfl
  change ‖(A.conjTranspose*A).det‖ = _
  rw [← det_submatrix_equiv_self (e q).toEquiv (A.conjTranspose*A)]
  change ‖((A.conjTranspose*A).submatrix (e q) (e q)).det‖ = _
  rw [hg]
  exact congrArg Complex.re (RCLike.norm_of_nonneg' (posSemidef_conjTranspose_mul_self B).det_nonneg)

end Dobrowolski
