import Dobrowolski.BlockFamily
import Dobrowolski.GramVolume

namespace Dobrowolski

open Finset Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem ordinal_in_fiber (l : Fin N → ι) (z : ι → ℂ) (hz : Function.Injective z)
    (q : ι) {m : ℕ} (e : Fin m ≃o {v : Fin N // l v=q}) (j : Fin m) :
    previousCount (z ∘ l) (e j).val (e j).val = j.val := by
  classical
  unfold previousCount
  rw [← Fin.card_Iio j]
  let f : Fin m ↪ Fin N := e.toEquiv.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have he : ((Iio (e j).val).filter (fun k => (z ∘ l) k = (z ∘ l) (e j).val)) =
      (Iio j).map f := by
    ext k
    simp only [mem_filter,mem_Iio,Function.comp_apply,mem_map]
    constructor
    · rintro ⟨hk,he⟩
      let v : {v : Fin N // l v=q} := ⟨k,(hz he).trans (e j).prop⟩
      refine ⟨e.symm v,?_,?_⟩
      · exact e.symm_apply_lt.mpr hk
      · exact congrArg Subtype.val (e.apply_symm_apply v)
    · rintro ⟨u,hu,rfl⟩
      exact ⟨e.strictMono hu,congrArg z ((e u).prop.trans (e j).prop.symm)⟩
  rw [he,card_map]

private theorem gram_norm_real {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α]
    (B : Matrix γ α ℂ) : ‖(B.conjTranspose*B).det‖ = (B.conjTranspose*B).det.re := by
  have hh := RCLike.norm_of_nonneg' (posSemidef_conjTranspose_mul_self B).det_nonneg
  exact congrArg Complex.re hh

/-- Upper bound for the full confluent determinant for an arbitrary
family of distinct nodes with arbitrary block multiplicities. -/
theorem confluent_ordinary_upper (l : Fin N → ι) (z : ι → ℂ) (hz : Function.Injective z)
    (hnz : ∀ q, z q ≠ 0) (m : ι → ℕ)
    (hc : ∀ q, (univ.filter (fun v => l v=q)).card=m q) :
    ‖(confluentMatrix (z ∘ l)).det‖^2 ≤
      ∏ q, (max 1 ‖z q‖^(2*m q*(N-m q)) * gramAtOne N (m q)) := by
  classical
  let V := (confluentMatrix (z ∘ l)).transpose
  have h := gram_partition V l
  have hv : ‖(V.conjTranspose*V).det‖ = ‖(confluentMatrix (z ∘ l)).det‖^2 := by
    rw [det_mul,det_conjTranspose,norm_mul,norm_star,← sq,det_transpose]
  rw [← hv]
  apply h.trans
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro q _
  let Y := {v : Fin N // l v=q}
  let B := V.submatrix id (fun v : Y => v.val)
  have hc' : Fintype.card Y = m q := by rw [← hc]; exact Fintype.card_subtype _
  let e := Fintype.orderIsoFinOfCardEq Y hc'
  have he : B.submatrix id e = derivativeBlock N (m q) (z q) := by
    ext i j
    change confluentMatrix (z ∘ l) (e j).val i = _
    rw [confluentMatrix_entry,ordinal_in_fiber l z hz q e j]
    change _ * (z (l (e j).val))^_ = _
    rw [(e j).prop]
    rfl
  have hGram : (B.conjTranspose*B).submatrix e e =
      (derivativeBlock N (m q) (z q)).conjTranspose * derivativeBlock N (m q) (z q) := by
    rw [← he,conjTranspose_submatrix]
    rfl
  change ‖(B.conjTranspose*B).det‖ ≤ _
  rw [← det_submatrix_equiv_self e.toEquiv (B.conjTranspose*B)]
  change ‖((B.conjTranspose*B).submatrix e e).det‖ ≤ _
  rw [hGram,gram_norm_real]
  exact gram_block_radius_bound N (m q) (hnz q)

end Dobrowolski
