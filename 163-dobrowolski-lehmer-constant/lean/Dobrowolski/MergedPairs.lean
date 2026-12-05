import Dobrowolski.ConfluentMinors
import Dobrowolski.GramVolume

namespace Dobrowolski

open Finset Matrix Polynomial Alternants

noncomputable def jetBlock {a : ℕ} (N : ℕ) (x : Fin a → ℂ) : Matrix (Fin N) (Fin a) ℂ :=
  Matrix.of fun i j => jet x j (X^i.val)

private theorem jetBlock_one (N a : ℕ) :
    jetBlock N (fun _ : Fin a => (1:ℂ)) = derivativeBlock N a 1 := by
  ext i j
  simp [jetBlock,jet,previousCount,derivativeBlock,coeff_X_add_one_pow]

private theorem confluent_one (a : ℕ) : (confluentMatrix (fun _ : Fin a => (1:ℂ))).det = 1 := by
  rw [det_confluentMatrix]
  simp

private theorem minor_radius {a N : ℕ} (x : Fin a → ℂ) (u : Fin a ↪o Fin N) :
    ‖((jetBlock N x).submatrix u id).det‖ ≤
      (‖(confluentMatrix x).det‖ * ∏ i, max 1 ‖x i‖^(N-a)) *
        ‖((jetBlock N (fun _ => (1:ℂ))).submatrix u id).det‖ := by
  let t (j : Fin a) := (u j).val
  have he (v : Fin a → ℂ) :
      ((jetBlock N v).submatrix u id).det = (confluentMatrix v).det * schur v t := by
    rw [← det_transpose]
    exact confluent_minor_eq v t
  have hB (i : Fin a) : t i ≤ (N-a)+i.val := by simpa [t,add_comm] using selected_le_index_add u i
  obtain ⟨m,hm,hl⟩ := schur_radius x t (fun _ _ h => u.strictMono h) hB
  rw [he,he,confluent_one,one_mul,hm,Complex.norm_natCast,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)

/-- The Gram determinant with arbitrary repeated nodes is bounded by the
ordinary confluent discriminant factor, times a sharp radial factor for
each variable and the one-node Gram determinant. -/
theorem gram_mixed_nodes {a N : ℕ} (x : Fin a → ℂ) :
    let B := jetBlock N x
    (B.conjTranspose * B).det.re ≤
      (‖(confluentMatrix x).det‖ * ∏ i, max 1 ‖x i‖^(N-a))^2 * gramAtOne N a := by
  classical
  let oneNode : Fin a → ℂ := fun _ => 1
  let c := ‖(confluentMatrix x).det‖ * ∏ i, max 1 ‖x i‖^(N-a)
  have ht (f : Fin a → Fin N) : ‖((jetBlock N x).submatrix f id).det‖ ≤
      c * ‖((jetBlock N oneNode).submatrix f id).det‖ := by
    by_cases hf : Function.Injective f
    · obtain ⟨u,σ,hu⟩ := sort_rows f hf
      have hm (w : Fin a → ℂ) : ‖((jetBlock N w).submatrix f id).det‖ =
          ‖((jetBlock N w).submatrix u id).det‖ := by
        have he : (jetBlock N w).submatrix f id =
            ((jetBlock N w).submatrix u id).submatrix σ id := by
          ext i j
          simp only [submatrix_apply,id_eq,hu i]
        rw [he,minor_norm_permute]
      rw [hm,hm]
      exact minor_radius x u
    · obtain ⟨i,j,hij,hn⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
        simpa only [Function.Injective,not_forall,exists_prop] using hf
      have hd (w : Fin a → ℂ) : ((jetBlock N w).submatrix f id).det = 0 :=
        det_zero_of_row_eq hn (funext fun k => by simp [hij])
      simp [hd]
  have h (f : Fin a → Fin N) := pow_le_pow_left₀ (norm_nonneg _) (ht f) 2
  simp only [mul_pow] at h
  have hh := Finset.sum_le_sum (s := univ) (fun f _ => h f)
  rw [← mul_sum,gram_ordered_minors,gram_ordered_minors,mul_left_comm (c^2)] at hh
  have hn : (0:ℝ) < Fintype.card (Equiv.Perm (Fin a)) := by exact_mod_cast Fintype.card_pos
  rw [mul_le_mul_iff_right₀ hn] at hh
  simpa only [oneNode,jetBlock_one,gramAtOne,c] using hh

def pairNodes (r : ℕ) (z w : ℂ) (i : Fin (r+r)) := if i.val < r then z else w

private theorem pair_det {r : ℕ} {z w : ℂ} (h : z ≠ w) :
    (confluentMatrix (pairNodes r z w)).det = (w-z)^(r*r) := by
  classical
  let x := pairNodes r z w
  let s := univ.filter (fun i : Fin (r+r) => i.val < r)
  have hs : s.card = r := by
    change (univ.filter _).card = _
    calc _ = ∑ i : Fin (r+r), if i.val < r then 1 else 0 := (Finset.sum_boole (R := ℕ) _ _).symm
         _ = _ := by rw [Fin.sum_univ_add]; simp
  have he (i : Fin (r+r)) : (∏ k ∈ (Iio i).filter (fun k => x k ≠ x i), (x i-x k)) =
      if i.val < r then 1 else (w-z)^r := by
    split_ifs with hi
    · have hnil : (Iio i).filter (fun k => x k ≠ x i) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro k hk
        have hh : k.val < i.val := (mem_Iio.mp (mem_filter.mp hk).1 : k < i)
        exact (mem_filter.mp hk).2 (by simp [x,pairNodes,hi,hh.trans hi])
      rw [hnil,prod_empty]
    · have heq : (Iio i).filter (fun k => x k ≠ x i) = s := by
        ext k
        simp only [mem_filter,mem_Iio,s,mem_univ,true_and]
        constructor
        · intro hh
          by_contra hk
          exact hh.2 (by simp [x,pairNodes,hi,hk])
        · intro hk
          exact ⟨show k.val < i.val by omega,by simpa [x,pairNodes,hi,hk] using h⟩
      rw [heq]
      calc _ = ∏ _k ∈ s, (w-z) := by
                  apply prod_congr rfl
                  intro k hk
                  simp [x,pairNodes,hi,(mem_filter.mp hk).2]
           _ = _ := by simp [hs]
  change (confluentMatrix x).det = _
  rw [det_confluentMatrix]
  simp_rw [he]
  rw [Fin.prod_univ_add]
  simp [← pow_mul]

/-- The merged reciprocal-pair bound before substitution of the logarithmic
radius. It applies to every exterior node and every interior node. -/
theorem gram_merged_pair {r N : ℕ} {z w : ℂ} (h : z ≠ w) (hz : 1 ≤ ‖z‖) (hw : ‖w‖ ≤ 1) :
    let B := jetBlock N (pairNodes r z w)
    (B.conjTranspose*B).det.re ≤
      ‖w-z‖^(2*r^2) * ‖z‖^(2*r*(N-(r+r))) * gramAtOne N (r+r) := by
  have he : (∏ i : Fin (r+r), max 1 ‖pairNodes r z w i‖^(N-(r+r))) =
      ‖z‖^((N-(r+r))*r) := by
    rw [Fin.prod_univ_add]
    simp [pairNodes,max_eq_right hz,max_eq_left hw, ← pow_mul]
  have hh := gram_mixed_nodes (N := N) (pairNodes r z w)
  rw [pair_det h,he,norm_pow,mul_pow,← pow_mul,← pow_mul] at hh
  rwa [show r*r*2 = 2*r^2 by ring,show (N-(r+r))*r*2 = 2*r*(N-(r+r)) by ring] at hh

end Dobrowolski
