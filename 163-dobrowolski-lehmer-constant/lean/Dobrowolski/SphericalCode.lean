import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Dobrowolski.SphericalCode

open Finset Matrix

variable {α ι : Type*} [Fintype α] [Fintype ι]

private theorem matrix_total_nonneg (A : Matrix α α ℝ) (h : A.PosSemidef) :
    0 ≤ ∑ u, ∑ v, A u v := by
  simpa [dotProduct,mulVec] using h.dotProduct_mulVec_nonneg (fun _ => (1:ℝ))

/-- The squared sum of the entries of a real Gram matrix dominates its
squared trace divided by the number of feature coordinates. -/
theorem gram_energy (b : ι → α → ℝ) :
    (∑ u, ∑ i, b i u ^ 2)^2 ≤
      (Fintype.card ι : ℝ) * ∑ u, ∑ v, (∑ i, b i u * b i v)^2 := by
  classical
  let e (i j : ι) := ∑ u, b i u*b j u
  have he : (∑ u, ∑ v, (∑ i, b i u*b i v)^2) = ∑ i, ∑ j, (e i j)^2 := by
    simp only [e,pow_two,Finset.sum_mul_sum]
    conv_lhs =>
      arg 2; ext u; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_lhs =>
      arg 2; ext u; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  have hdiag : (∑ i, e i i^2) ≤ ∑ i, ∑ j, e i j^2 := by
    apply sum_le_sum
    intro i _
    exact single_le_sum (fun j _ => sq_nonneg (e i j)) (mem_univ i)
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1:ℝ)) (fun i => e i i)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
  rw [sum_comm,he]
  simpa only [e,← sq] using hc.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _))

/-- The expected constant contribution of a spectral mixture follows
from the individual layer energies and positivity of cross products. -/
theorem mixture_energy (P : ι → Matrix α α ℝ) (hP : ∀ i, (P i).PosSemidef)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hunit : ∑ i, (c i)^2 = 1)
    (henergy : ∀ i, (Fintype.card α : ℝ)^2 ≤ ∑ u, ∑ v, (P i u v)^2) :
    (Fintype.card α : ℝ)^2 ≤ ∑ u, ∑ v, (∑ i, c i * P i u v)^2 := by
  classical
  let w (i j : ι) := (c i*c j) * ∑ u, ∑ v, P i u v * P j u v
  have hw (i j : ι) : 0 ≤ w i j := mul_nonneg (mul_nonneg (hc i) (hc j))
    (matrix_total_nonneg _ ((hP i).hadamard (hP j)))
  have he : (∑ u, ∑ v, (∑ i, c i*P i u v)^2) = ∑ i, ∑ j, w i j := by
    simp only [w,pow_two,Finset.sum_mul_sum]
    conv_rhs => simp only [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext u; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_lhs =>
      arg 2; ext u; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  rw [he]
  calc _ = ∑ i, (c i)^2*(Fintype.card α:ℝ)^2 := by rw [← sum_mul,hunit,one_mul]
       _ ≤ ∑ i, w i i := by
         apply sum_le_sum
         intro i _
         simpa only [w,← sq] using mul_le_mul_of_nonneg_left (henergy i) (sq_nonneg (c i))
       _ ≤ _ := sum_le_sum (fun i _ => single_le_sum (fun j _ => hw i j) (mem_univ i))

/-- The finite-code linear-programming inequality. The spectral remainder
is the matrix with entries (t-η)g(t) from the Jacobi recurrence. -/
theorem spectral_card_bound [Nonempty α] (t G : Matrix α α ℝ) {η s D : ℝ}
    (hs : s < η) (hsone : s ≤ 1) (ht : ∀ u, t u u = 1)
    (hcode : ∀ u v, u ≠ v → t u v ≤ s)
    (hG : G.PosSemidef)
    (hR : (Matrix.of fun u v => (t u v-η)*G u v).PosSemidef)
    (hen : (Fintype.card α : ℝ)^2 ≤ ∑ u, ∑ v, G u v ^ 2)
    (hd : ∀ u, G u u^2 ≤ D) :
    (Fintype.card α : ℝ) ≤ (1-s)/(η-s)*D := by
  classical
  have hpos := matrix_total_nonneg _ (hR.hadamard hG)
  change 0 ≤ ∑ u, ∑ v, ((t u v-η)*G u v)*G u v at hpos
  have hpoly : ∀ u v, (t u v-s)*G u v^2 =
      (η-s)*G u v^2 + ((t u v-η)*G u v)*G u v := by intros; ring
  have h₀ : (η-s) * (Fintype.card α : ℝ)^2 ≤ ∑ u, ∑ v, (t u v-s)*G u v^2 := by
    simp_rw [hpoly,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hen (sub_nonneg.mpr hs.le)).trans (le_add_of_nonneg_right hpos)
  have hu (u : α) : ∑ v, (t u v-s)*G u v^2 ≤ (1-s)*D := by
    calc _ ≤ ∑ v : α, if v=u then (1-s)*D else 0 := by
           apply sum_le_sum
           intro v _
           split_ifs with h
           · subst v
             rw [ht]
             exact mul_le_mul_of_nonneg_left (hd u) (sub_nonneg.mpr hsone)
           · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hcode u v (Ne.symm h))) (sq_nonneg _)
         _ = _ := by simp
  have hh := h₀.trans (sum_le_sum (fun u _ => hu u))
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  have hp : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hh' : (Fintype.card α:ℝ) * ((η-s)*Fintype.card α) ≤
      (Fintype.card α:ℝ)*((1-s)*D) := by convert hh using 1; ring
  have hf := (mul_le_mul_iff_right₀ hp).mp hh'
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hs)]
  linarith

end Dobrowolski.SphericalCode
