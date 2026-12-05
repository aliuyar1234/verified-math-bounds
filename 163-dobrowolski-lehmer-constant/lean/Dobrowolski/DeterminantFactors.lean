import Dobrowolski.Confluent
import Dobrowolski.Discriminant
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

namespace Dobrowolski

open Finset Matrix Polynomial

/-- Coincident nodes correspond to derivatives and introduce no internal
difference in the confluent determinant. -/
noncomputable def nodeDistance (z w : ℂ) : ℝ := if z = w then 1 else ‖z-w‖

private theorem nodeDistance_symm (z w : ℂ) : nodeDistance z w = nodeDistance w z := by
  by_cases h : z=w
  · subst w; rfl
  · simp [nodeDistance,h,Ne.symm h,norm_sub_rev]

theorem confluent_square_all_pairs {N : ℕ} (x : Fin N → ℂ) :
    ‖(confluentMatrix x).det‖^2 = ∏ i, ∏ j, nodeDistance (x i) (x j) := by
  classical
  have he (i : Fin N) : (∏ k ∈ (Iio i).filter (fun k => x k ≠ x i), ‖x i-x k‖) =
      ∏ k ∈ Iio i, nodeDistance (x i) (x k) := by
    rw [prod_filter]
    apply prod_congr rfl
    intro k _
    by_cases h : x i=x k <;> simp [nodeDistance,h,Ne.symm]
  rw [det_confluentMatrix,norm_prod]
  simp_rw [norm_prod,he]
  have hi : (∏ i, ∏ k ∈ Iio i, nodeDistance (x i) (x k)) =
      ∏ k, ∏ i ∈ Ioi k, nodeDistance (x i) (x k) := by
    have hlo (i : Fin N) : (∏ k ∈ Iio i, nodeDistance (x i) (x k)) =
        ∏ k, if k < i then nodeDistance (x i) (x k) else 1 := by
      simpa only [mem_Iio] using (prod_ite_mem_eq (Iio i) (fun k => nodeDistance (x i) (x k))).symm
    have hhi (k : Fin N) : (∏ i ∈ Ioi k, nodeDistance (x i) (x k)) =
        ∏ i, if k < i then nodeDistance (x i) (x k) else 1 := by
      simpa only [mem_Ioi] using (prod_ite_mem_eq (Ioi k) (fun i => nodeDistance (x i) (x k))).symm
    simp_rw [hlo,hhi]
    rw [prod_comm]
  rw [hi]
  calc _ = ∏ i, ∏ j ∈ Ioi i, nodeDistance (x j) (x i)*nodeDistance (x i) (x j) := by
             simp only [← prod_pow]
             apply prod_congr rfl
             intro i _
             apply prod_congr rfl
             intro j _
             rw [sq,nodeDistance_symm (x i) (x j)]
       _ = ∏ i, ∏ j ∈ {i}ᶜ, nodeDistance (x j) (x i) :=
             prod_prod_Ioi_mul_eq_prod_prod_off_diag _
       _ = _ := by
             apply prod_congr rfl
             intro i _
             rw [← prod_ite_mem_eq ({i}ᶜ : Finset (Fin N))]
             apply prod_congr rfl
             intro j _
             by_cases h : j=i
             · subst j; simp [nodeDistance]
             · simp [h,nodeDistance_symm (x i) (x j)]

/-- Group the ordered pair product by each distinct powered root. The
cardinality of its fiber is its block multiplicity. -/
theorem confluent_square_fibers {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : Fin N → ι) (z : ι → ℂ) :
    ‖(confluentMatrix (z ∘ l)).det‖^2 =
      ∏ i, ∏ j, nodeDistance (z i) (z j)^
        ((univ.filter (fun k => l k=i)).card*(univ.filter (fun k => l k=j)).card) := by
  classical
  let m (i : ι) := (univ.filter (fun k => l k=i)).card
  have regroup (g : ι → ℝ) : (∏ k, g (l k)) = ∏ i, g i ^ m i := by
    rw [← Finset.prod_fiberwise' univ l g]
    simp [m]
  rw [confluent_square_all_pairs]
  change (∏ a, ∏ b, nodeDistance (z (l a)) (z (l b))) = _
  rw [regroup (fun i => ∏ b, nodeDistance (z i) (z (l b)))]
  apply prod_congr rfl
  intro i _
  rw [regroup (fun j => nodeDistance (z i) (z j)),← prod_pow]
  apply prod_congr rfl
  intro j _
  rw [← pow_mul,Nat.mul_comm]

noncomputable def rootProduct {ι : Type*} (s : Finset ι) (z : ι → ℂ) : ℂ[X] :=
  ∏ i ∈ s, (X-C (z i))

private theorem rootProduct_monic {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    (rootProduct s z).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem rootProduct_resultant {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (z : ι → ℂ) (w : κ → ℂ) :
    ‖(rootProduct s z).resultant (rootProduct t w)‖ = ∏ i ∈ s, ∏ j ∈ t, ‖z i-w j‖ := by
  classical
  unfold rootProduct
  rw [resultant_prod_left _ _ _ _ (by simp) le_rfl,norm_prod]
  apply prod_congr rfl
  intro i _
  rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ le_rfl,eval_prod,norm_prod]
  simp

theorem rootProduct_discriminant {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ) :
    ‖(rootProduct s z).discr‖ = ∏ i ∈ s, ∏ j ∈ s, if i=j then 1 else ‖z i-z j‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp [rootProduct,show (1:ℂ[X]).discr=1 by rw [← C_1,discr_C]]
  | insert a s ha ih =>
    have hlin : rootProduct {a} z = X-C (z a) := by simp [rootProduct]
    have hfac : rootProduct (insert a s) z = (X-C (z a))*rootProduct s z := by simp [rootProduct,ha]
    have hr := rootProduct_resultant {a} s z z
    rw [hlin,prod_singleton] at hr
    rw [hfac,monic_discr_mul_norm _ _ (monic_X_sub_C _) (rootProduct_monic s z),
      discr_of_degree_eq_one (degree_X_sub_C _),hr,ih,prod_insert ha,prod_insert ha]
    simp only [norm_one,eq_self,ite_true,one_mul]
    have hneq (i : ι) (hi : i ∈ s) : i ≠ a := fun e => ha (e ▸ hi)
    have hprod : (∏ j ∈ s, if a=j then 1 else ‖z a-z j‖) = ∏ j ∈ s, ‖z a-z j‖ :=
      prod_congr rfl fun j hj => by simp [Ne.symm (hneq j hj)]
    rw [hprod]
    have hx : (∏ i ∈ s, ∏ j ∈ insert a s, if i=j then 1 else ‖z i-z j‖) =
        (∏ i ∈ s, ‖z a-z i‖) * ∏ i ∈ s, ∏ j ∈ s, if i=j then 1 else ‖z i-z j‖ := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i hi => by rw [prod_insert ha]; simp [hneq i hi,norm_sub_rev (z i) (z a)]
    rw [hx]
    ring

/-- The arithmetic factorization for a family of monic polynomials with
simple disjoint roots. Each ordered pair of different polynomials supplies
one resultant and each polynomial supplies its discriminant. -/
theorem confluent_arithmetic_factors {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {N : ℕ} (l : Fin N → ι × κ) (z : ι → κ → ℂ)
    (hz : Function.Injective (Function.uncurry z)) (m : ι → ℕ)
    (hc : ∀ q : ι × κ, (univ.filter (fun k => l k=q)).card = m q.1)
    (F : ι → ℂ[X]) (hF : ∀ i, F i = rootProduct univ (z i)) :
    ‖(confluentMatrix (Function.uncurry z ∘ l)).det‖^2 =
      ∏ i, ∏ j, (if i=j then ‖(F i).discr‖ else ‖(F i).resultant (F j)‖)^(m i*m j) := by
  classical
  rw [confluent_square_fibers]
  simp_rw [hc]
  simp only [Fintype.prod_prod_type,Function.uncurry_apply_pair]
  apply prod_congr rfl
  intro i _
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  simp only [prod_pow]
  congr 1
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl,hF,rootProduct_discriminant]
    apply prod_congr rfl
    intro a _
    apply prod_congr rfl
    intro b _
    by_cases hab : a=b
    · subst b; simp [nodeDistance]
    · have hne : z i a ≠ z i b := fun he => hab (congrArg Prod.snd
        (hz (a₁ := (i,a)) (a₂ := (i,b)) he))
      simp [nodeDistance,hab,hne]
  · rw [ite_eq_right hij,hF i,hF j,rootProduct_resultant]
    apply prod_congr rfl
    intro a _
    apply prod_congr rfl
    intro b _
    have hne : z i a ≠ z j b := fun he => hij (congrArg Prod.fst
      (hz (a₁ := (i,a)) (a₂ := (j,b)) he))
    simp [nodeDistance,hne]

end Dobrowolski
