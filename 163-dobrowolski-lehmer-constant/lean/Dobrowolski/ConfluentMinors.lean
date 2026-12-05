import Dobrowolski.Alternants

namespace Dobrowolski.Alternants

open Finset Matrix Polynomial

variable {R : Type*} [Field R] [DecidableEq R]

private noncomputable def basisPoly : {n : ℕ} → (Fin n → R) → Fin n → R[X]
  | 0, _, i => i.elim0
  | n+1, x, i => Fin.cases 1
      (fun j => (X-C (x 0))*basisPoly (fun k : Fin n => x k.succ) j) i

omit [DecidableEq R] in
private theorem reconstruct {n : ℕ} (x : Fin n → R) (p : R[X]) :
    ∃ q, p = (∑ i, newton x i p • basisPoly x i) + (∏ i, (X-C (x i)))*q := by
  induction n generalizing p with
  | zero => exact ⟨p,by simp⟩
  | succ n ih =>
    let b := X-C (x 0)
    let u : Fin n → R := fun i => x i.succ
    obtain ⟨q,hq⟩ := ih u (p /ₘ b)
    refine ⟨q,?_⟩
    have h := modByMonic_add_div p b
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    conv_lhs => rw [← h,hq]
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ]
    simp only [newton,Fin.cases_zero,Fin.cases_succ,basisPoly,leval_apply,
      LinearMap.comp_apply,divByMonicHom_apply,smul_eq_C_mul,mul_one]
    dsimp [b,u]
    simp only [mul_add,mul_sum]
    ring_nf

noncomputable def jet {n : ℕ} (x : Fin n → R) (i : Fin n) : R[X] →ₗ[R] R :=
  (lcoeff R (previousCount x i i)).comp (taylor (x i))

private theorem jet_vanish {n : ℕ} (x : Fin n → R) (i : Fin n) (q : R[X]) :
    jet x i ((∏ j, (X-C (x j)))*q) = 0 := by
  classical
  let s := univ.filter (fun j => x j = x i)
  have hc : previousCount x i i < s.card := by
    apply card_lt_card
    apply (ssubset_iff_of_subset (filter_subset_filter _ (subset_univ (Iio i)))).2
    exact ⟨i,by simp,by simp⟩
  have he : (∏ j ∈ s, taylor (x i) (X-C (x j))) = X^s.card := by
    calc _ = ∏ _j ∈ s, (X:R[X]) := by
               apply prod_congr rfl
               intro j hj
               rw [(mem_filter.mp hj).2]
               simp
         _ = _ := by simp
  change (taylor (x i) _).coeff _ = 0
  rw [taylor_mul]
  change (((taylorAlgHom (x i)) (∏ j, (X-C (x j)))) * _).coeff _ = 0
  rw [map_prod, ← prod_filter_mul_prod_filter_not (s := univ) (p := fun j => x j=x i)]
  change ((∏ j ∈ s, taylor (x i) (X-C (x j))) * _ * _).coeff _ = 0
  rw [he,mul_assoc,coeff_X_pow_mul']
  simp [not_le.mpr hc]

private theorem jet_factor {n : ℕ} (x : Fin n → R) (p : Fin n → R[X]) :
    Matrix.of (fun i j => jet x i (p j)) =
      (Matrix.of fun i j => jet x i (basisPoly x j)) *
        (Matrix.of fun i j => newton x i (p j)) := by
  ext i j
  obtain ⟨q,hq⟩ := reconstruct x (p j)
  change jet x i (p j) = _
  conv_lhs => rw [hq]
  simp only [map_add,map_sum,map_smul,jet_vanish,add_zero,smul_eq_mul,mul_apply,of_apply]
  apply sum_congr rfl
  intro k _
  ring

/-- All minors of a confluent Vandermonde factor exactly, including when
nodes coincide and derivatives occur at either end of a reciprocal pair. -/
theorem confluent_minor_eq {n : ℕ} (x : Fin n → R) (t : Fin n → ℕ) :
    (Matrix.of fun i j => jet x i (X^t j)).det =
      (confluentMatrix x).det * schur x t := by
  have h := congrArg det (jet_factor x (fun j => X^t j))
  have hbase := congrArg det (jet_factor x (fun j => X^j.val))
  rw [det_mul] at h hbase
  change (confluentMatrix x).det = _ * schur x (fun j => j.val) at hbase
  rw [schur_identity,mul_one] at hbase
  exact h.trans (congrArg (fun v => v*schur x t) hbase.symm)

end Dobrowolski.Alternants
