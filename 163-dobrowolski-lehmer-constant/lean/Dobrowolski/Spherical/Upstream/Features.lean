import Mathlib

/-!
Finite spherical-code estimates adapted from OpenAI's ten-proofs, MetricCodes.lean.
Revision 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6. Distributed under the Apache
License, Version 2.0. See the accompanying LICENSE file.
-/

namespace SpherePacking

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

structure SphericalCode (n : ℕ) (s : ℝ) where
  points : Finset (Euclidean n)
  unit_norm : ∀ x ∈ points, ‖x‖ = 1
  inner_le : ∀ x ∈ points, ∀ y ∈ points, x ≠ y →
    ⟪x, y⟫_ℝ ≤ s

def PositiveDefiniteKernel {α : Type*} (K : α → α → ℝ) : Prop :=
  ∀ (C : Finset α) (w : α → ℝ),
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, w x * w y * K x y

def unitSphere (n : ℕ) : Set (Euclidean n) :=
  {x | ‖x‖ = 1}

theorem weighted_gram_sum_eq_norm_sq {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Finset α) (w : α → ℝ) (v : α → E) :
    (∑ x ∈ C, ∑ y ∈ C, w x * w y * ⟪v x, v y⟫_ℝ) =
      ‖∑ x ∈ C, w x • v x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [real_inner_comm (v x) (v y), mul_assoc]

theorem weighted_gram_sum_nonnegative {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Finset α) (w : α → ℝ) (v : α → E) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, w x * w y * ⟪v x, v y⟫_ℝ := by
  rw [weighted_gram_sum_eq_norm_sq]
  exact sq_nonneg _

theorem positiveDefiniteKernel_of_features {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : α → E) :
    PositiveDefiniteKernel (fun x y => ⟪v x, v y⟫_ℝ) := by
  intro C w
  exact weighted_gram_sum_nonnegative C w v

theorem positiveDefiniteKernel_finset_sum {α ι : Type*}
    (I : Finset ι) (K : ι → α → α → ℝ)
    (hK : ∀ i ∈ I, PositiveDefiniteKernel (K i)) :
    PositiveDefiniteKernel (fun x y => ∑ i ∈ I, K i x y) := by
  intro C w
  calc
    0 ≤ ∑ i ∈ I, ∑ x ∈ C, ∑ y ∈ C,
        w x * w y * K i x y := by
      exact Finset.sum_nonneg fun i hi => hK i hi C w
    _ = ∑ x ∈ C, ∑ i ∈ I, ∑ y ∈ C,
        w x * w y * K i x y := by
      rw [Finset.sum_comm]
    _ = ∑ x ∈ C, ∑ y ∈ C, ∑ i ∈ I,
        w x * w y * K i x y := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
    _ = ∑ x ∈ C, ∑ y ∈ C,
        w x * w y * (∑ i ∈ I, K i x y) := by
      simp_rw [Finset.mul_sum]

theorem finite_linear_programming_bound {α : Type*}
    (C : Finset α) (f : α → α → ℝ) {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (hdiag : ∀ x ∈ C, f x x ≤ B)
    (hoff : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → f x y ≤ 0)
    (hpositive : (C.card : ℝ) ^ 2 * c ≤
      ∑ x ∈ C, ∑ y ∈ C, f x y) :
    (C.card : ℝ) ≤ B / c := by
  classical
  have hsum :
      (∑ x ∈ C, ∑ y ∈ C, f x y) ≤ (C.card : ℝ) * B := by
    calc
      (∑ x ∈ C, ∑ y ∈ C, f x y) ≤
          ∑ x ∈ C, ∑ y ∈ C, if x = y then B else 0 := by
            exact Finset.sum_le_sum fun x hx =>
              Finset.sum_le_sum fun y hy => by
                split_ifs with hxy
                · subst y
                  exact hdiag x hx
                · exact hoff x hx y hy hxy
      _ = (C.card : ℝ) * B := by
        simp
  by_cases hC : C.card = 0
  · rw [hC]
    norm_num
    exact div_nonneg hB hc.le
  · have hcard : 0 < (C.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hC
    apply (le_div_iff₀ hc).2
    nlinarith [hpositive, hsum]

def polynomialLaplacian (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n,
    (MvPolynomial.pderiv i).toLinearMap.comp
      (MvPolynomial.pderiv i).toLinearMap

@[simp] theorem polynomialLaplacian_apply (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialLaplacian n p =
      ∑ i : Fin n, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) := by
  simp [polynomialLaplacian]

def harmonicHomogeneousSubmodule (n k : ℕ) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.homogeneousSubmodule (Fin n) ℝ k ⊓
    LinearMap.ker (polynomialLaplacian n)

@[simp] theorem mem_harmonicHomogeneousSubmodule
    {n k : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    p ∈ harmonicHomogeneousSubmodule n k ↔
      p.IsHomogeneous k ∧
        ∑ i : Fin n,
          MvPolynomial.pderiv i (MvPolynomial.pderiv i p) = 0 := by
  simp [harmonicHomogeneousSubmodule]

theorem harmonicPolynomial_euler {n k : ℕ}
    (p : harmonicHomogeneousSubmodule n k) :
    (∑ i : Fin n,
      MvPolynomial.X i * MvPolynomial.pderiv i
        (p : MvPolynomial (Fin n) ℝ)) =
      k • (p : MvPolynomial (Fin n) ℝ) := by
  apply MvPolynomial.IsHomogeneous.sum_X_mul_pderiv
  exact (mem_harmonicHomogeneousSubmodule (p : MvPolynomial (Fin n) ℝ)).mp
    p.property |>.1

def finiteHilbertSchmidtKernel {α ι F E : Type*}
    [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ F)
    (A : α → F →ₗ[ℝ] E) (x y : α) : ℝ :=
  ∑ i : ι, ⟪A x (b i), A y (b i)⟫_ℝ

theorem finiteHilbertSchmidtKernel_positive
    {α ι F E : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ F)
    (A : α → F →ₗ[ℝ] E) :
    PositiveDefiniteKernel (finiteHilbertSchmidtKernel b A) := by
  classical
  unfold finiteHilbertSchmidtKernel
  apply positiveDefiniteKernel_finset_sum Finset.univ
    (fun i x y => ⟪A x (b i), A y (b i)⟫_ℝ)
  intro i hi
  exact positiveDefiniteKernel_of_features (fun x => A x (b i))

theorem finiteHilbertSchmidtKernel_eq_trace
    {α ι F E : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis ι ℝ F)
    (A : α → F →ₗ[ℝ] E) (x y : α) :
    finiteHilbertSchmidtKernel b A x y =
      ((A x).adjoint ∘ₗ A y).trace ℝ F := by
  unfold finiteHilbertSchmidtKernel
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i hi
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]

theorem orthogonal_three_channel_inner {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p m r : α → E) (a b : ℝ)
    (hpm : ∀ x y, ⟪p x, m y⟫_ℝ = 0)
    (hpr : ∀ x y, ⟪p x, r y⟫_ℝ = 0)
    (hmr : ∀ x y, ⟪m x, r y⟫_ℝ = 0)
    (x y : α) :
    ⟪a • p x + b • m x + r x,
      a • p y + b • m y + r y⟫_ℝ =
      a ^ 2 * ⟪p x, p y⟫_ℝ +
        b ^ 2 * ⟪m x, m y⟫_ℝ + ⟪r x, r y⟫_ℝ := by
  have hmp : ⟪m x, p y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hpm y x
  have hrp : ⟪r x, p y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hpr y x
  have hrm : ⟪r x, m y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hmr y x
  simp only [inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    hpm x y, hpr x y, hmr x y, hmp, hrp, hrm,
    mul_zero, add_zero, zero_add]
  ring

theorem finiteHilbertSchmidtKernel_three_channel
    {α ι F E : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (basis : OrthonormalBasis ι ℝ F)
    (P M R : α → F →ₗ[ℝ] E) (a b : ℝ)
    (hPM : ∀ x y i, ⟪P x (basis i), M y (basis i)⟫_ℝ = 0)
    (hPR : ∀ x y i, ⟪P x (basis i), R y (basis i)⟫_ℝ = 0)
    (hMR : ∀ x y i, ⟪M x (basis i), R y (basis i)⟫_ℝ = 0)
    (x y : α) :
    finiteHilbertSchmidtKernel basis
        (fun z => a • P z + b • M z + R z) x y =
      a ^ 2 * finiteHilbertSchmidtKernel basis P x y +
        b ^ 2 * finiteHilbertSchmidtKernel basis M x y +
        finiteHilbertSchmidtKernel basis R x y := by
  unfold finiteHilbertSchmidtKernel
  calc
    (∑ i : ι,
      ⟪(a • P x + b • M x + R x) (basis i),
        (a • P y + b • M y + R y) (basis i)⟫_ℝ) =
        ∑ i : ι,
          (a ^ 2 * ⟪P x (basis i), P y (basis i)⟫_ℝ +
            b ^ 2 * ⟪M x (basis i), M y (basis i)⟫_ℝ +
            ⟪R x (basis i), R y (basis i)⟫_ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      simpa only [LinearMap.add_apply, LinearMap.smul_apply] using
        orthogonal_three_channel_inner
          (fun z => P z (basis i))
          (fun z => M z (basis i))
          (fun z => R z (basis i)) a b
          (fun u v => hPM u v i)
          (fun u v => hPR u v i)
          (fun u v => hMR u v i) x y
    _ = a ^ 2 * (∑ i : ι, ⟪P x (basis i), P y (basis i)⟫_ℝ) +
        b ^ 2 * (∑ i : ι, ⟪M x (basis i), M y (basis i)⟫_ℝ) +
        (∑ i : ι, ⟪R x (basis i), R y (basis i)⟫_ℝ) := by
      simp_rw [Finset.sum_add_distrib, Finset.mul_sum]

def mixedHilbertSchmidtKernel
    {α ι F E G : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (basis : OrthonormalBasis ι ℝ G)
    (A : α → F →ₗ[ℝ] E) (B : α → F →ₗ[ℝ] G) :
    α → α → ℝ :=
  finiteHilbertSchmidtKernel basis
    (fun x => A x ∘ₗ (B x).adjoint)

end

noncomputable section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Gegenbauer

def recurrenceDenominator (n i : ℕ) : ℝ :=
  (i : ℝ) + (n : ℝ) - 2

def forwardCoefficient (n i : ℕ) : ℝ :=
  (2 * (i : ℝ) + (n : ℝ) - 2) / recurrenceDenominator n i

def backwardCoefficient (n i : ℕ) : ℝ :=
  (i : ℝ) / recurrenceDenominator n i

def normalized (n : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | i + 2 =>
      Polynomial.C (forwardCoefficient n (i + 1)) * Polynomial.X *
          normalized n (i + 1) -
        Polynomial.C (backwardCoefficient n (i + 1)) * normalized n i

@[simp] theorem normalized_zero (n : ℕ) : normalized n 0 = 1 := rfl

@[simp] theorem normalized_one (n : ℕ) :
    normalized n 1 = Polynomial.X := rfl

theorem normalized_add_two (n i : ℕ) :
    normalized n (i + 2) =
      Polynomial.C (forwardCoefficient n (i + 1)) * Polynomial.X *
          normalized n (i + 1) -
        Polynomial.C (backwardCoefficient n (i + 1)) * normalized n i := rfl

theorem recurrenceDenominator_pos {n i : ℕ}
    (hn : 2 ≤ n) (hi : 0 < i) : 0 < recurrenceDenominator n i := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  unfold recurrenceDenominator
  linarith

theorem forwardCoefficient_pos {n i : ℕ}
    (hn : 2 ≤ n) (hi : 0 < i) : 0 < forwardCoefficient n i := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  unfold forwardCoefficient
  apply div_pos
  · linarith
  · exact recurrenceDenominator_pos hn hi

theorem backwardCoefficient_pos {n i : ℕ}
    (hn : 2 ≤ n) (hi : 0 < i) : 0 < backwardCoefficient n i := by
  unfold backwardCoefficient
  exact div_pos (by exact_mod_cast hi) (recurrenceDenominator_pos hn hi)

theorem normalized_eval_one {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    (normalized n i).eval 1 = 1 := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more i hi hi' =>
      have hd : recurrenceDenominator n (i + 1) ≠ 0 :=
        ne_of_gt (recurrenceDenominator_pos hn (by omega))
      simp [normalized_add_two, hi, hi', forwardCoefficient,
        backwardCoefficient]
      unfold recurrenceDenominator at hd ⊢
      push_cast at hd ⊢
      field_simp [hd]; ring

theorem normalized_natDegree {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    (normalized n i).natDegree = i := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more i hi hi' =>
      have hf : forwardCoefficient n (i + 1) ≠ 0 :=
        ne_of_gt (forwardCoefficient_pos hn (by omega))
      have hb : backwardCoefficient n (i + 1) ≠ 0 :=
        ne_of_gt (backwardCoefficient_pos hn (by omega))
      have hp : normalized n (i + 1) ≠ 0 := by
        intro h
        have heval := normalized_eval_one hn (i + 1)
        simp [h] at heval
      have hmain :
          (Polynomial.C (forwardCoefficient n (i + 1)) * Polynomial.X *
            normalized n (i + 1)).natDegree = i + 2 := by
        rw [mul_assoc, Polynomial.natDegree_C_mul hf,
          Polynomial.natDegree_X_mul hp, hi']
      have hsmall :
          (Polynomial.C (backwardCoefficient n (i + 1)) *
            normalized n i).natDegree = i := by
        rw [Polynomial.natDegree_C_mul hb, hi]
      rw [normalized_add_two,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
      exact hmain

def harmonicDimension (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 =>
      (n + i - 1).choose (i + 1) + (n + i - 2).choose i

@[simp] theorem harmonicDimension_zero (n : ℕ) :
    harmonicDimension n 0 = 1 := rfl

theorem harmonicDimension_succ (n i : ℕ) :
    harmonicDimension n (i + 1) =
      (n + i - 1).choose (i + 1) + (n + i - 2).choose i := rfl

theorem harmonicDimension_pos {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    0 < harmonicDimension n i := by
  cases i with
  | zero => simp
  | succ i =>
      have hle : i + 1 ≤ n + i - 1 := by omega
      have hc : 0 < (n + i - 1).choose (i + 1) :=
        Nat.choose_pos hle
      exact Nat.add_pos_left hc ((n + i - 2).choose i)

theorem harmonicDimension_branch_step {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    harmonicDimension (n + 1) (i + 1) =
      harmonicDimension (n + 1) i + harmonicDimension n (i + 1) := by
  cases i with
  | zero =>
      simp [harmonicDimension, Nat.choose_one_right]
      omega
  | succ i =>
      simp only [harmonicDimension]
      have h₁ : n + 1 + (i + 1) - 1 = (n + i) + 1 := by omega
      have h₂ : n + 1 + (i + 1) - 2 = n + i := by omega
      have h₃ : n + 1 + i - 1 = n + i := by omega
      have h₄ : n + 1 + i - 2 = n + i - 1 := by omega
      have h₅ : n + (i + 1) - 1 = n + i := by omega
      have h₆ : n + (i + 1) - 2 = n + i - 1 := by omega
      rw [h₁, h₂, h₃, h₄, h₅, h₆]
      have hbase : n + i = (n + i - 1) + 1 := by omega
      have htop :
          (n + i + 1).choose (i + 2) =
            (n + i).choose (i + 1) + (n + i).choose (i + 2) := by
        simpa [Nat.succ_eq_add_one] using
          (Nat.choose_succ_succ (n + i) (i + 1))
      have hmid :
          (n + i).choose (i + 1) =
            (n + i - 1).choose i + (n + i - 1).choose (i + 1) := by
        rw [hbase]
        simpa [Nat.succ_eq_add_one] using
          (Nat.choose_succ_succ (n + i - 1) i)
      simp only [Nat.add_assoc, Nat.reduceAdd] at htop hmid ⊢
      omega

theorem harmonicDimension_branch_sum {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (∑ r ∈ Finset.range (k + 1), harmonicDimension n r) =
      harmonicDimension (n + 1) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      simpa [Finset.sum_range_succ, ih, Nat.add_assoc] using
        (harmonicDimension_branch_step hn k).symm

def fibreDimension (n k : ℕ) : ℕ := harmonicDimension (n - 1) k

def channelDimension (n r : ℕ) : ℕ := harmonicDimension (n - 2) r

theorem fibreDimension_pos {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    0 < fibreDimension n k := by
  apply harmonicDimension_pos (i := k)
  omega

def alphaSq (n k i : ℕ) : ℝ :=
  (((i : ℝ) - (k : ℝ) + 1) *
    ((i : ℝ) + (k : ℝ) + (n : ℝ) - 2)) /
    (((i : ℝ) + 1) * (2 * (i : ℝ) + (n : ℝ) - 2))

def betaSq (n k i : ℕ) : ℝ :=
  (((i : ℝ) - (k : ℝ)) *
    ((i : ℝ) + (k : ℝ) + (n : ℝ) - 3)) /
    (((i : ℝ) + (n : ℝ) - 3) *
      (2 * (i : ℝ) + (n : ℝ) - 2))

def jacobiCoefficient (n k i : ℕ) : ℝ :=
  (((i : ℝ) - (k : ℝ) + 1) *
    ((i : ℝ) + (k : ℝ) + (n : ℝ) - 2)) /
    Real.sqrt
      (((i : ℝ) + 1) * ((i : ℝ) + (n : ℝ) - 2) *
        (2 * (i : ℝ) + (n : ℝ) - 2) *
        (2 * (i : ℝ) + (n : ℝ)))

theorem alphaSq_pos {n k i : ℕ}
    (hn : 3 ≤ n) (hki : k ≤ i) : 0 < alphaSq n k i := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hki' : (k : ℝ) ≤ i := by exact_mod_cast hki
  have hi' : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold alphaSq
  apply div_pos
  · apply mul_pos <;> linarith
  · apply mul_pos <;> linarith

theorem jacobiCoefficient_pos {n k i : ℕ}
    (hn : 3 ≤ n) (hki : k ≤ i) : 0 < jacobiCoefficient n k i := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hki' : (k : ℝ) ≤ i := by exact_mod_cast hki
  have hi' : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold jacobiCoefficient
  apply div_pos
  · apply mul_pos <;> linarith
  · apply Real.sqrt_pos.2
    have h₁ : 0 < (i : ℝ) + 1 := by linarith
    have h₂ : 0 < (i : ℝ) + (n : ℝ) - 2 := by linarith
    have h₃ : 0 < 2 * (i : ℝ) + (n : ℝ) - 2 := by linarith
    have h₄ : 0 < 2 * (i : ℝ) + (n : ℝ) := by linarith
    exact mul_pos (mul_pos (mul_pos h₁ h₂) h₃) h₄

def jacobiMatrix (n k L : ℕ) :
    Matrix (Fin (L - k + 1)) (Fin (L - k + 1)) ℝ :=
  fun p q =>
    if p.val + 1 = q.val then
      jacobiCoefficient n k (k + p.val)
    else if q.val + 1 = p.val then
      jacobiCoefficient n k (k + q.val)
    else
      0

theorem jacobiMatrix_symmetric (n k L : ℕ) :
    (jacobiMatrix n k L).transpose = jacobiMatrix n k L := by
  ext p q
  simp only [Matrix.transpose_apply]
  by_cases hpq : p.val + 1 = q.val
  · have hqp : q.val + 1 ≠ p.val := by omega
    simp [jacobiMatrix, hpq, hqp]
  · by_cases hqp : q.val + 1 = p.val
    · simp [jacobiMatrix, hpq, hqp]
    · simp [jacobiMatrix, hpq, hqp]

theorem jacobiMatrix_upper_pos {n k L : ℕ}
    (hn : 3 ≤ n) (p q : Fin (L - k + 1))
    (hpq : p.val + 1 = q.val) : 0 < jacobiMatrix n k L p q := by
  simp [jacobiMatrix, hpq]
  exact jacobiCoefficient_pos hn (by omega)

end Gegenbauer

end

end SpherePacking
