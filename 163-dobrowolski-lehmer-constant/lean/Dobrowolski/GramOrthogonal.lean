import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

namespace Dobrowolski.GramOrthogonal

open Finset Nat Polynomial Matrix Function
open scoped fwdDiff

/-- Count a subset by the position of its middle chosen element. -/
theorem middle_choose (n j k : ℕ) :
    ∑ i ∈ range n, i.choose j * (n-1-i).choose k = n.choose (j+k+1) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    cases k with
    | zero =>
      simp only [add_zero, choose_zero_right, mul_one]
      have h := ih 0
      simp only [choose_zero_right, mul_one, add_zero] at h
      rw [h, Nat.choose_succ_succ, Nat.add_comm]
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have he (i : ℕ) (hi : i ∈ range n) :
          (n-i).choose (k+1) = (n-1-i).choose k + (n-1-i).choose (k+1) := by
        have := mem_range.mp hi
        conv_lhs => rw [show n-i = (n-1-i)+1 by omega, Nat.choose_succ_succ]
      simp_rw [sum_congr rfl fun i hi => congrArg (i.choose j * ·) (he i hi)]
      simp only [mul_add, sum_add_distrib, ih]
      rw [Nat.choose_succ_succ]
      congr 1

private theorem summation_by_parts (n : ℕ) (u v : ℕ → ℚ) (hl : u 0 = 0) (hr : u (n+1) = 0) :
    ∑ i ∈ range (n+1), (u (i+1)-u i)*v i =
      -∑ i ∈ range n, u (i+1)*(v (i+1)-v i) := by
  simp only [sub_mul, sum_sub_distrib, mul_sub]
  rw [sum_range_succ (fun i => u (i+1)*v i), sum_range_succ' (fun i => u i*v i)]
  simp [hr,hl]

private theorem iter_parts {N j : ℕ} (hj : j ≤ N) (u v : ℕ → ℚ)
    (hl : ∀ i < j, u i = 0) (hr : ∀ i, N ≤ i → i < N+j → u i = 0) :
    ∑ i ∈ range N, (Δ_[1]^[j] u i)*v i =
      (-1:ℚ)^j * ∑ i ∈ range (N-j), u (i+j)*(Δ_[1]^[j] v i) := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih (by omega) _ (fun i hi => by
      change u (i+1)-u i = 0
      rw [hl _ (by omega), hl _ (by omega), sub_self]) (fun i hi hu => by
      change u (i+1)-u i = 0
      rw [hr _ (by omega) (by omega), hr _ hi (by omega), sub_self])]
    let m := N-(j+1)
    have hm : N-j = m+1 := by dsimp [m]; omega
    have H := summation_by_parts m (fun i => u (i+j)) (Δ_[1]^[j] v)
      (by apply hl; omega) (by apply hr <;> dsimp [m] <;> omega)
    rw [hm, Function.iterate_succ_apply', pow_succ]
    simp only [fwdDiff] at *
    rw [show (∑ i ∈ range (m+1), (u (i+j+1)-u (i+j))*(Δ_[1]^[j] v i)) =
      -∑ i ∈ range m, u (i+(j+1))*((Δ_[1]^[j] v (i+1))-(Δ_[1]^[j] v i)) by
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H]
    ring

private noncomputable def polyWeight (N j : ℕ) : ℚ[X] :=
  descPochhammer ℚ j * (descPochhammer ℚ j).comp (C (N+j-1:ℚ)-X)

/-- On the required rows the polynomial weight is a product of two
binomial coefficients multiplied by the square of a factorial. -/
private theorem weight_eval {N j i : ℕ} (hi : i+1 ≤ N+j) :
    (polyWeight N j).eval (i:ℚ) = (j.factorial:ℚ)^2 *
      (i.choose j : ℚ) * ((N+j-1-i).choose j : ℚ) := by
  have he : (N:ℚ)+j-1-i = ((N+j-1-i:ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [polyWeight, eval_mul, eval_comp, eval_sub, eval_C, eval_X, he,
    Nat.cast_choose_eq_descPochhammer_div (K := ℚ), Nat.cast_choose_eq_descPochhammer_div (K := ℚ)]
  field_simp

private theorem reflected_degree (c : ℚ) : (C c-X).natDegree = 1 := by
  rw [← neg_sub X (C c), natDegree_neg, natDegree_X_sub_C]

private theorem weight_leading (N j : ℕ) : (polyWeight N j).leadingCoeff = (-1)^j := by
  rw [polyWeight, leadingCoeff_mul, leadingCoeff_comp (by rw [reflected_degree]; decide),
    (monic_descPochhammer ℚ j).leadingCoeff, descPochhammer_natDegree,
    ← neg_sub X (C _), leadingCoeff_neg, leadingCoeff_X_sub_C, one_mul, one_mul]

private theorem weight_degree (N j : ℕ) : (polyWeight N j).natDegree = j+j := by
  let c : ℚ := N+j-1
  have hn : (descPochhammer ℚ j).comp (C c-X) ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    rw [leadingCoeff_comp (by rw [reflected_degree]; decide), (monic_descPochhammer ℚ j).leadingCoeff,
      ← neg_sub X (C c), leadingCoeff_neg, leadingCoeff_X_sub_C]
    simp
  rw [polyWeight,natDegree_mul (monic_descPochhammer ℚ j).ne_zero hn,natDegree_comp,
    reflected_degree,descPochhammer_natDegree,mul_one]

private noncomputable def gridWeight (N j t : ℕ) : ℚ := (polyWeight N j).eval t

private noncomputable def dual (N j : ℕ) : ℕ → ℚ := Δ_[1]^[j] (gridWeight N j)

private theorem middle_weight_sum {N j : ℕ} (hj : j < N) :
    ∑ i ∈ range (N-j), gridWeight N j (i+j) =
      (j.factorial:ℚ)^2*(N+j).choose (j+j+1) := by
  let c (i : ℕ) := i.choose j * (N+j-1-i).choose j
  have hc : ∑ i ∈ Ico j N, c i = ∑ i ∈ range (N+j), c i := by
    apply sum_subset
    · intro i hi
      have := (mem_Ico.mp hi).2
      exact mem_range.mpr (by omega)
    · intro i hi hnot
      have hi' := mem_range.mp hi
      by_cases h : i < j
      · simp [c,Nat.choose_eq_zero_of_lt h]
      · have : N ≤ i := by
          by_contra! hN
          exact hnot (mem_Ico.mpr ⟨le_of_not_gt h,hN⟩)
        simp [c,Nat.choose_eq_zero_of_lt (by omega : N+j-1-i < j)]
  rw [middle_choose] at hc
  rw [sum_Ico_eq_sum_range] at hc
  have hcast : ∑ i ∈ range (N-j), (c (j+i):ℚ) = (N+j).choose (j+j+1) := by exact_mod_cast hc
  rw [← hcast, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [gridWeight,weight_eval (by omega)]
  simp [c, Nat.add_comm i j, mul_assoc]

private theorem diff_choose_self (j : ℕ) :
    Δ_[1]^[j] (fun n : ℕ => (n.choose j : ℚ)) = fun _ => 1 := by
  simpa only [zero_add, Nat.add_zero, Nat.choose_zero_right,Nat.cast_one] using
    (fwdDiff_iter_choose (R := ℚ) 0 j)

private theorem diff_choose_lower {j k : ℕ} (hk : k < j) :
    Δ_[1]^[j] (fun n : ℕ => (n.choose k : ℚ)) = fun _ => 0 := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_lt hk
  rw [show j = m+1+k by omega, iterate_add_apply, diff_choose_self,
    iterate_succ_apply, fwdDiff_const]
  funext i
  simp [fwdDiff_iter_eq_sum_shift]

private theorem inner_dual {N j k : ℕ} (hj : j < N) (hk : k ≤ j) :
    ∑ i ∈ range N, dual N j i * (i.choose k : ℚ) =
      if k = j then (-1:ℚ)^j*(j.factorial:ℚ)^2*(N+j).choose (j+j+1) else 0 := by
  have hl (i : ℕ) (h : i < j) : gridWeight N j i = 0 := by
    rw [gridWeight, weight_eval (by omega), Nat.choose_eq_zero_of_lt h]
    simp
  have hr (i : ℕ) (h : N ≤ i) (hi : i < N+j) : gridWeight N j i = 0 := by
    rw [gridWeight, weight_eval (by omega), Nat.choose_eq_zero_of_lt (by omega : N+j-1-i < j)]
    simp
  unfold dual
  rw [iter_parts hj.le _ _ hl hr]
  by_cases he : k = j
  · subst k
    simp [diff_choose_self, middle_weight_sum hj, mul_assoc]
  · simp [he,diff_choose_lower (lt_of_le_of_ne hk he)]

private theorem grid_diff_eval (N j k t : ℕ) :
    Δ_[1]^[k] (gridWeight N j) t = Δ_[1]^[k] (polyWeight N j).eval (t:ℚ) := by
  simp only [fwdDiff_iter_eq_sum_shift, gridWeight, nsmul_eq_mul, Nat.cast_add, mul_one,
    Nat.cast_id]

private noncomputable def coefficient (N j k : ℕ) : ℚ :=
  Δ_[1]^[k+j] (polyWeight N j).eval 0

private theorem coefficient_high {N j k : ℕ} (hk : j < k) : coefficient N j k = 0 := by
  unfold coefficient
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by rw [weight_degree]; omega)]
  rfl

private theorem coefficient_self (N j : ℕ) :
    coefficient N j j = (-1:ℚ)^j*(j+j).factorial := by
  unfold coefficient
  rw [← weight_degree N j, Polynomial.fwdDiff_iter_degree_eq_factorial, weight_leading, weight_degree]
  rfl

private theorem dual_expansion (N j t : ℕ) :
    dual N j t = ∑ k ∈ range (j+1), (t.choose k : ℚ)*coefficient N j k := by
  have hh := shift_eq_sum_fwdDiff_iter 1 (dual N j) t 0
  simp only [Nat.cast_id, zero_add, nsmul_eq_mul, mul_one] at hh
  have hc (k : ℕ) : Δ_[1]^[k] (dual N j) 0 = coefficient N j k := by
    rw [dual, ← iterate_add_apply, grid_diff_eval, coefficient, Nat.cast_zero]
  simp_rw [hc] at hh
  rw [hh]
  apply sum_congr_of_eq_on_inter
  · intro k hk hk'
    simp only [mem_range] at hk hk'
    rw [coefficient_high (by omega), mul_zero]
  · intro k hk hk'
    simp only [mem_range] at hk hk'
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · intros; rfl

/-- The binomial columns are the divided derivatives evaluated at one. -/
def binomialBlock (N a : ℕ) : Matrix (Fin N) (Fin a) ℚ :=
  Matrix.of fun t j => (t.val.choose j.val : ℚ)

/-- Exact squared Gram volume of any number of consecutive derivative
columns at one. -/
theorem gram_binomialBlock {N a : ℕ} (ha : a ≤ N) :
    ((binomialBlock N a).transpose * binomialBlock N a).det =
      ∏ j : Fin a, ((N+j.val).choose (j.val+j.val+1):ℚ)/(j.val+j.val).choose j.val := by
  let B := binomialBlock N a
  let C : Matrix (Fin a) (Fin a) ℚ := Matrix.of fun k j => coefficient N j.val k.val
  let D : Matrix (Fin N) (Fin a) ℚ := Matrix.of fun t j => dual N j.val t.val
  have hD : B*C = D := by
    ext t j
    rw [Matrix.mul_apply]
    change (∑ k : Fin a, (t.val.choose k.val:ℚ)*coefficient N j.val k.val) = _
    rw [Fin.sum_univ_eq_sum_range
      (fun k => (t.val.choose k:ℚ)*coefficient N j.val k)]
    change ∑ k ∈ range a, _ = dual N j.val t.val
    rw [dual_expansion]
    symm
    apply sum_subset (range_mono (Nat.succ_le_of_lt j.isLt))
    intro k _ h
    rw [coefficient_high (by simp only [mem_range] at h; omega),mul_zero]
  have hC : C.IsUpperTriangular := by
    intro k j hj
    exact coefficient_high hj
  let E := B.transpose*D
  have hE (i j : Fin a) (hij : i ≤ j) :
      E i j = if i.val=j.val then (-1:ℚ)^j.val*(j.val.factorial:ℚ)^2*
        (N+j.val).choose (j.val+j.val+1) else 0 := by
    change (B.transpose*D) i j = _
    rw [Matrix.mul_apply]
    change (∑ t : Fin N, (t.val.choose i.val:ℚ)*dual N j.val t.val) = _
    rw [Fin.sum_univ_eq_sum_range
      (fun t => (t.choose i.val:ℚ)*dual N j.val t)]
    simpa only [mul_comm (dual N j.val _)] using inner_dual (j.isLt.trans_le ha) hij
  have htri : E.IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp only [hE i j h.le, show ¬i.val=j.val from (fun he => h.ne (Fin.ext he)), ite_false]
  have heq : E = (B.transpose*B)*C := by
    dsimp only [E]
    rw [← hD, Matrix.mul_assoc]
  have hdet := congrArg Matrix.det heq
  rw [Matrix.det_mul,Matrix.det_of_isLowerTriangular _ htri,Matrix.det_of_isUpperTriangular hC] at hdet
  have he (j : Fin a) : E j j = (-1:ℚ)^j.val*(j.val.factorial:ℚ)^2*
      (N+j.val).choose (j.val+j.val+1) := by simp only [hE j j le_rfl, ite_true]
  have hc (j : Fin a) : C j j = (-1:ℚ)^j.val*(j.val+j.val).factorial := coefficient_self N j.val
  simp_rw [he,hc] at hdet
  change (B.transpose*B).det = _
  apply mul_right_cancel₀ (b := ∏ j : Fin a, (-1:ℚ)^j.val*((j.val+j.val).factorial:ℚ))
    (by apply Finset.prod_ne_zero_iff.mpr; intro j _; positivity)
  rw [← hdet, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hn := Nat.add_choose_mul_factorial_mul_factorial j.val j.val
  have hc0 : (0:ℚ) < (j.val+j.val).choose j.val := by
    exact_mod_cast Nat.choose_pos (by omega : j.val ≤ j.val+j.val)
  have heq' : ((j.val+j.val).factorial:ℚ) =
      ((j.val+j.val).choose j.val:ℚ) * j.val.factorial * j.val.factorial := by exact_mod_cast hn.symm
  rw [heq']
  field_simp

end Dobrowolski.GramOrthogonal
