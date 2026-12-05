import Dobrowolski.Spherical.Upstream.Features

/-!
Finite spherical-code estimates adapted from OpenAI's ten-proofs, MetricCodes.lean.
Revision 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6. Distributed under the Apache
License, Version 2.0. See the accompanying LICENSE file.
-/

namespace SpherePacking

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

theorem mvPolynomial_pderiv_commute
    {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
      simp [Pi.single_apply, hp]
      split <;> split <;> simp_all <;> ring

def directionalDerivative (n : ℕ) (x : Euclidean n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, x i • (MvPolynomial.pderiv i).toLinearMap

@[simp] theorem directionalDerivative_apply
    (n : ℕ) (x : Euclidean n) (p : MvPolynomial (Fin n) ℝ) :
    directionalDerivative n x p =
      ∑ i : Fin n, x i • MvPolynomial.pderiv i p := by
  simp [directionalDerivative]

def directionalDerivation (n : ℕ) (x : Euclidean n) :
    Derivation ℝ (MvPolynomial (Fin n) ℝ)
      (MvPolynomial (Fin n) ℝ) :=
  ∑ i : Fin n, x i • MvPolynomial.pderiv i

@[simp] theorem directionalDerivation_apply
    (n : ℕ) (x : Euclidean n) (p : MvPolynomial (Fin n) ℝ) :
    directionalDerivation n x p = directionalDerivative n x p := by
  classical
  have hsum (s : Finset (Fin n)) :
      (∑ i ∈ s, x i • MvPolynomial.pderiv i) p =
        ∑ i ∈ s, x i • MvPolynomial.pderiv i p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp [ha, Derivation.smul_apply, ih]
  simp [directionalDerivation, directionalDerivative_apply, hsum]

theorem directionalDerivative_mul
    {n : ℕ} (x : Euclidean n)
    (p q : MvPolynomial (Fin n) ℝ) :
    directionalDerivative n x (p * q) =
      directionalDerivative n x p * q +
        p * directionalDerivative n x q := by
  have h := (directionalDerivation n x).leibniz p q
  rw [directionalDerivation_apply, directionalDerivation_apply,
    directionalDerivation_apply] at h
  calc
    directionalDerivative n x (p * q) =
        p * directionalDerivative n x q +
          q * directionalDerivative n x p := by
            simpa [smul_eq_mul] using h
    _ = directionalDerivative n x p * q +
          p * directionalDerivative n x q := by
            ring

def axisPolynomial (n : ℕ) (x : Euclidean n) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.C (x i) * MvPolynomial.X i

@[simp] theorem pderiv_axisPolynomial
    {n : ℕ} (x : Euclidean n) (i : Fin n) :
    MvPolynomial.pderiv i (axisPolynomial n x) =
      MvPolynomial.C (x i) := by
  classical
  simp [axisPolynomial, Pi.single_apply]

theorem directionalDerivative_axisPolynomial
    {n : ℕ} (x y : Euclidean n) :
    directionalDerivative n x (axisPolynomial n y) =
      MvPolynomial.C ⟪x, y⟫_ℝ := by
  classical
  calc
    directionalDerivative n x (axisPolynomial n y) =
        ∑ i : Fin n, x i • MvPolynomial.C (y i) := by
          simp
    _ = ∑ i : Fin n, MvPolynomial.C (x i * y i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← MvPolynomial.C_mul', ← MvPolynomial.C_mul]
    _ = MvPolynomial.C (∑ i : Fin n, x i * y i) := by
          rw [map_sum]
    _ = MvPolynomial.C ⟪x, y⟫_ℝ := by
          simp [PiLp.inner_apply, mul_comm]

theorem pderiv_directionalDerivative
    {n : ℕ} (x : Euclidean n) (i : Fin n)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv i (directionalDerivative n x p) =
      directionalDerivative n x (MvPolynomial.pderiv i p) := by
  classical
  simp only [directionalDerivative_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(MvPolynomial.pderiv i).map_smul,
    mvPolynomial_pderiv_commute i j p]

theorem polynomialLaplacian_directionalDerivative
    {n : ℕ} (x : Euclidean n) (p : MvPolynomial (Fin n) ℝ) :
    polynomialLaplacian n (directionalDerivative n x p) =
      directionalDerivative n x (polynomialLaplacian n p) := by
  classical
  calc
    polynomialLaplacian n (directionalDerivative n x p) =
        ∑ i : Fin n, MvPolynomial.pderiv i
          (MvPolynomial.pderiv i (directionalDerivative n x p)) := by
          rw [polynomialLaplacian_apply]
    _ = ∑ i : Fin n, directionalDerivative n x
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [pderiv_directionalDerivative,
            pderiv_directionalDerivative]
    _ = directionalDerivative n x
          (∑ i : Fin n,
            MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
          rw [map_sum]
    _ = directionalDerivative n x (polynomialLaplacian n p) := by
          rw [polynomialLaplacian_apply]

theorem directionalDerivative_isHomogeneous
    {n k : ℕ} (x : Euclidean n)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous k) :
    (directionalDerivative n x p).IsHomogeneous (k - 1) := by
  rw [directionalDerivative_apply]
  apply MvPolynomial.IsHomogeneous.sum Finset.univ _ (k - 1)
  intro i hi
  change x i • MvPolynomial.pderiv i p ∈
    MvPolynomial.homogeneousSubmodule (Fin n) ℝ (k - 1)
  exact (MvPolynomial.homogeneousSubmodule (Fin n) ℝ (k - 1)).smul_mem
    (x i) hp.pderiv

theorem axisPolynomial_isHomogeneous
    {n : ℕ} (x : Euclidean n) :
    (axisPolynomial n x).IsHomogeneous 1 := by
  unfold axisPolynomial
  apply MvPolynomial.IsHomogeneous.sum Finset.univ _ 1
  intro i hi
  simpa using
    (MvPolynomial.isHomogeneous_C (Fin n) (x i)).mul
      (MvPolynomial.isHomogeneous_X ℝ i)

@[simp] theorem polynomialLaplacian_axisPolynomial
    {n : ℕ} (x : Euclidean n) :
    polynomialLaplacian n (axisPolynomial n x) = 0 := by
  simp [polynomialLaplacian_apply, pderiv_axisPolynomial]

theorem directionalDerivative_axisPolynomial_self
    {n : ℕ} (x : Euclidean n) (hx : ‖x‖ = 1) :
    directionalDerivative n x (axisPolynomial n x) = 1 := by
  rw [directionalDerivative_axisPolynomial,
    real_inner_self_eq_norm_sq, hx]
  norm_num

theorem directionalDerivative_mem_harmonic
    {n k : ℕ} (x : Euclidean n)
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ harmonicHomogeneousSubmodule n (k + 1)) :
    directionalDerivative n x p ∈ harmonicHomogeneousSubmodule n k := by
  have hp' := (mem_harmonicHomogeneousSubmodule p).mp hp
  apply (mem_harmonicHomogeneousSubmodule
    (directionalDerivative n x p)).mpr
  constructor
  · simpa using directionalDerivative_isHomogeneous x hp'.1
  · rw [← polynomialLaplacian_apply,
      polynomialLaplacian_directionalDerivative]
    have hzero : polynomialLaplacian n p = 0 := by
      simpa only [polynomialLaplacian_apply] using hp'.2
    rw [hzero, map_zero]

def harmonicDirectionalDerivative
    (n k : ℕ) (x : Euclidean n) :
    harmonicHomogeneousSubmodule n (k + 1) →ₗ[ℝ]
      harmonicHomogeneousSubmodule n k :=
  (directionalDerivative n x).restrict
    (fun _ hp => directionalDerivative_mem_harmonic x hp)

def tangentHarmonicSubmodule
    (n k : ℕ) (x : Euclidean n) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  harmonicHomogeneousSubmodule n k ⊓
    LinearMap.ker (directionalDerivative n x)

@[simp] theorem mem_tangentHarmonicSubmodule
    {n k : ℕ} (x : Euclidean n)
    (p : MvPolynomial (Fin n) ℝ) :
    p ∈ tangentHarmonicSubmodule n k x ↔
      p.IsHomogeneous k ∧
      polynomialLaplacian n p = 0 ∧
      directionalDerivative n x p = 0 := by
  simp [tangentHarmonicSubmodule, harmonicHomogeneousSubmodule,
    and_assoc]

namespace Fischer

abbrev MultiIndex (n : ℕ) := Fin n →₀ ℕ

def degreeIndices (n m : ℕ) : Finset (MultiIndex n) :=
  Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) m

abbrev DegreeIndex (n m : ℕ) := ↥(degreeIndices n m)

abbrev Homogeneous (n m : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin n) ℝ m

abbrev CoefficientSpace (n m : ℕ) :=
  EuclideanSpace ℝ (DegreeIndex n m)

@[simp] theorem mem_degreeIndices {n m : ℕ} (a : MultiIndex n) :
    a ∈ degreeIndices n m ↔ a.degree = m := by
  simp [degreeIndices, Finset.mem_finsuppAntidiag,
    Finsupp.degree_eq_sum]

def multiFactorial {n : ℕ} (a : MultiIndex n) : ℝ :=
  ∏ i : Fin n, (a i).factorial

theorem multiFactorial_pos {n : ℕ} (a : MultiIndex n) :
    0 < multiFactorial a := by
  unfold multiFactorial
  exact Finset.prod_pos fun i hi => by
    exact_mod_cast Nat.factorial_pos (a i)

theorem multiFactorial_add_single {n : ℕ}
    (a : MultiIndex n) (i : Fin n) :
    multiFactorial (a + Finsupp.single i 1) =
      ((a i + 1 : ℕ) : ℝ) * multiFactorial a := by
  classical
  unfold multiFactorial
  calc
    (∏ j : Fin n,
      (((a + (Finsupp.single i 1 : MultiIndex n)) j).factorial : ℝ)) =
        ∏ j : Fin n,
          ((if j = i then ((a i + 1 : ℕ) : ℝ) else 1) *
            ((a j).factorial : ℝ)) := by
      apply Finset.prod_congr rfl
      intro j hj
      by_cases h : j = i
      · subst j
        simp [Nat.factorial_succ]
      · simp [h]
    _ = (∏ j : Fin n,
          if j = i then ((a i + 1 : ℕ) : ℝ) else 1) *
          ∏ j : Fin n, ((a j).factorial : ℝ) := by
      rw [Finset.prod_mul_distrib]
    _ = ((a i + 1 : ℕ) : ℝ) *
          (∏ j : Fin n, ((a j).factorial : ℝ)) := by simp

theorem coeff_pderiv (n : ℕ) (i : Fin n) (a : MultiIndex n)
    (p : MvPolynomial (Fin n) ℝ) :
    (AddMonoidAlgebra.coeff (MvPolynomial.pderiv i p) a) =
      ((a i + 1 : ℕ) : ℝ) *
        (AddMonoidAlgebra.coeff p (a + Finsupp.single i 1)) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial b c =>
      rw [MvPolynomial.pderiv_monomial,
        MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      by_cases hb : b i = 0
      · have hne : b ≠ a + Finsupp.single i 1 := by
          intro heq
          have hi := congrArg (fun d : MultiIndex n => d i) heq
          simp [hb] at hi
        simp [hb, hne]
      · by_cases hba : b - Finsupp.single i 1 = a
        · have hshift : b = a + Finsupp.single i 1 := by
            have hcancel := Finsupp.sub_add_single_one_cancel hb
            rw [hba] at hcancel
            exact hcancel.symm
          subst b
          simp
          ring
        · have hne : b ≠ a + Finsupp.single i 1 := by
            intro heq
            apply hba
            rw [heq]
            ext j
            by_cases hji : j = i
            · subst j
              simp
            · simp
          simp [hba, hne]
  | add p q hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
      ring

def polynomialInner (n : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) : ℝ :=
  Finsupp.sum (AddMonoidAlgebra.coeff p) fun a c =>
    multiFactorial a * c * (AddMonoidAlgebra.coeff q a)

@[simp] theorem polynomialInner_monomial (n : ℕ)
    (a : MultiIndex n) (c : ℝ)
    (q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n (MvPolynomial.monomial a c) q =
      multiFactorial a * c * (AddMonoidAlgebra.coeff q a) := by
  unfold polynomialInner
  rw [MvPolynomial.sum_monomial_eq]
  simp

theorem polynomialInner_add_left (n : ℕ)
    (p q r : MvPolynomial (Fin n) ℝ) :
    polynomialInner n (p + q) r =
      polynomialInner n p r + polynomialInner n q r := by
  unfold polynomialInner
  apply Finsupp.sum_add_index'
  · intro a
    ring
  · intro a b c
    ring

theorem polynomialInner_add_right (n : ℕ)
    (p q r : MvPolynomial (Fin n) ℝ) :
    polynomialInner n p (q + r) =
      polynomialInner n p q + polynomialInner n p r := by
  unfold polynomialInner
  simp only [MvPolynomial.sum_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]

theorem polynomialInner_comm (n : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n p q = polynomialInner n q p := by
  classical
  unfold polynomialInner
  rw [MvPolynomial.sum_def, MvPolynomial.sum_def]
  calc
    (∑ a ∈ p.support,
      multiFactorial a *
        (AddMonoidAlgebra.coeff p a) * (AddMonoidAlgebra.coeff q a)) =
      ∑ a ∈ p.support ∪ q.support,
        multiFactorial a *
          (AddMonoidAlgebra.coeff p a) * (AddMonoidAlgebra.coeff q a) := by
          apply Finset.sum_subset Finset.subset_union_left
          intro a ha hnot
          have hzero : (AddMonoidAlgebra.coeff p a) = 0 :=
            MvPolynomial.notMem_support_iff.mp hnot
          simp [hzero]
    _ = ∑ a ∈ q.support ∪ p.support,
        multiFactorial a *
          (AddMonoidAlgebra.coeff q a) * (AddMonoidAlgebra.coeff p a) := by
          rw [Finset.union_comm]
          apply Finset.sum_congr rfl
          intro a ha
          ring
    _ = ∑ a ∈ q.support,
        multiFactorial a *
          (AddMonoidAlgebra.coeff q a) * (AddMonoidAlgebra.coeff p a) := by
          symm
          apply Finset.sum_subset Finset.subset_union_left
          intro a ha hnot
          have hzero : (AddMonoidAlgebra.coeff q a) = 0 :=
            MvPolynomial.notMem_support_iff.mp hnot
          simp [hzero]

theorem polynomialInner_self_nonneg (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    0 ≤ polynomialInner n p p := by
  unfold polynomialInner
  rw [MvPolynomial.sum_def]
  apply Finset.sum_nonneg
  intro a ha
  calc
    0 ≤ multiFactorial a *
        ((AddMonoidAlgebra.coeff p a)) ^ 2 :=
      mul_nonneg (multiFactorial_pos a).le
        (sq_nonneg ((AddMonoidAlgebra.coeff p a)))
    _ = multiFactorial a *
        (AddMonoidAlgebra.coeff p a) * (AddMonoidAlgebra.coeff p a) := by
      ring

theorem polynomialInner_self_pos (n : ℕ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ≠ 0) :
    0 < polynomialInner n p p := by
  unfold polynomialInner
  rw [MvPolynomial.sum_def]
  apply Finset.sum_pos
  · intro a ha
    have hcoeff : (AddMonoidAlgebra.coeff p a) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp ha
    calc
      0 < multiFactorial a *
          ((AddMonoidAlgebra.coeff p a)) ^ 2 :=
        mul_pos (multiFactorial_pos a)
          (sq_pos_of_ne_zero hcoeff)
      _ = multiFactorial a *
          (AddMonoidAlgebra.coeff p a) * (AddMonoidAlgebra.coeff p a) := by
        ring
  · exact MvPolynomial.support_nonempty.mpr hp

@[simp] theorem polynomialInner_self_eq_zero (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialInner n p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    exact (ne_of_gt (polynomialInner_self_pos n hp)) h
  · rintro rfl
    simp [polynomialInner]

theorem polynomialInner_smul_left (n : ℕ) (c : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n (c • p) q = c * polynomialInner n p q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a d =>
      rw [MvPolynomial.smul_monomial,
        polynomialInner_monomial, polynomialInner_monomial]
      change
        multiFactorial a * (c * d) * (AddMonoidAlgebra.coeff q a) =
          c * (multiFactorial a * d * (AddMonoidAlgebra.coeff q a))
      ring
  | add p q hp hq =>
      rw [smul_add, polynomialInner_add_left,
        polynomialInner_add_left, hp, hq]
      ring

theorem polynomialInner_smul_right (n : ℕ) (c : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n p (c • q) = c * polynomialInner n p q := by
  unfold polynomialInner
  simp only [MvPolynomial.sum_def, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem polynomialInner_sum_left {ι : Type*} (n : ℕ)
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n (∑ i ∈ s, f i) q =
      ∑ i ∈ s, polynomialInner n (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomialInner, MvPolynomial.sum_def]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, polynomialInner_add_left,
        ih, Finset.sum_insert hi]

theorem polynomialInner_sum_right {ι : Type*} (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) :
    polynomialInner n p (∑ i ∈ s, f i) =
      ∑ i ∈ s, polynomialInner n p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomialInner, MvPolynomial.sum_def]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, polynomialInner_add_right,
        ih, Finset.sum_insert hi]

theorem polynomialInner_X_mul (n : ℕ) (i : Fin n)
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n (MvPolynomial.X i * p) q =
      polynomialInner n p (MvPolynomial.pderiv i q) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
      have hmono :
          MvPolynomial.X i * MvPolynomial.monomial a c =
            MvPolynomial.monomial (Finsupp.single i 1 + a) c := by
        simpa using
          (MvPolynomial.monomial_single_add
            (R := ℝ) (n := i) (e := 1) (s := a) (a := c)).symm
      have hshift :
          Finsupp.single i 1 + a = a + Finsupp.single i 1 :=
        add_comm _ _
      rw [hmono, polynomialInner_monomial,
        polynomialInner_monomial, coeff_pderiv, hshift,
        multiFactorial_add_single]
      ring
  | add p q hp hq =>
      rw [mul_add, polynomialInner_add_left,
        polynomialInner_add_left, hp, hq]

theorem polynomialInner_radial_laplacian (n : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n
        ((∑ i : Fin n, MvPolynomial.X i ^ 2) * p) q =
      polynomialInner n p
        (∑ i : Fin n,
          MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) := by
  classical
  calc
    polynomialInner n
        ((∑ i : Fin n, MvPolynomial.X i ^ 2) * p) q =
      polynomialInner n
        (∑ i : Fin n, MvPolynomial.X i ^ 2 * p) q := by
          rw [Finset.sum_mul]
    _ = ∑ i : Fin n,
        polynomialInner n (MvPolynomial.X i ^ 2 * p) q := by
          simpa using polynomialInner_sum_left n
            Finset.univ (fun i : Fin n =>
              MvPolynomial.X i ^ 2 * p) q
    _ = ∑ i : Fin n,
        polynomialInner n p
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [pow_two, mul_assoc, polynomialInner_X_mul,
            polynomialInner_X_mul]
    _ = polynomialInner n p
        (∑ i : Fin n,
          MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) := by
          simpa using
            (polynomialInner_sum_right n p Finset.univ
              (fun i : Fin n =>
                MvPolynomial.pderiv i
                  (MvPolynomial.pderiv i q))).symm

theorem polynomialInner_axis_directional (n : ℕ)
    (x : SpherePacking.Euclidean n)
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n (SpherePacking.axisPolynomial n x * p) q =
      polynomialInner n p
        (SpherePacking.directionalDerivative n x q) := by
  classical
  rw [SpherePacking.axisPolynomial,
    SpherePacking.directionalDerivative_apply]
  calc
    polynomialInner n
        ((∑ i : Fin n,
          MvPolynomial.C (x i) * MvPolynomial.X i) * p) q =
      polynomialInner n
        (∑ i : Fin n,
          MvPolynomial.C (x i) *
            (MvPolynomial.X i * p)) q := by
          rw [Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = ∑ i : Fin n,
        polynomialInner n
          (MvPolynomial.C (x i) *
            (MvPolynomial.X i * p)) q := by
          simpa using polynomialInner_sum_left n
            Finset.univ (fun i : Fin n =>
              MvPolynomial.C (x i) *
                (MvPolynomial.X i * p)) q
    _ = ∑ i : Fin n,
        polynomialInner n p
          (x i • MvPolynomial.pderiv i q) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [MvPolynomial.C_mul', polynomialInner_smul_left,
            polynomialInner_smul_right, polynomialInner_X_mul]
    _ = polynomialInner n p
        (∑ i : Fin n,
          x i • MvPolynomial.pderiv i q) := by
          simpa using
            (polynomialInner_sum_right n p Finset.univ
              (fun i : Fin n =>
                x i • MvPolynomial.pderiv i q)).symm

def coefficientEmbedding (n m : ℕ) :
    Homogeneous n m →ₗ[ℝ] CoefficientSpace n m where
  toFun p :=
    WithLp.toLp 2 fun a : DegreeIndex n m =>
      Real.sqrt (multiFactorial (a : MultiIndex n)) *
        (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n))
  map_add' p q := by
    ext a
    change
      Real.sqrt (multiFactorial (a : MultiIndex n)) *
          (AddMonoidAlgebra.coeff ((p : MvPolynomial (Fin n) ℝ) +
              (q : MvPolynomial (Fin n) ℝ)) (a : MultiIndex n)) =
        Real.sqrt (multiFactorial (a : MultiIndex n)) *
            (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) +
          Real.sqrt (multiFactorial (a : MultiIndex n)) *
            (AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) (a : MultiIndex n))
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    ring
  map_smul' c p := by
    ext a
    change
      Real.sqrt (multiFactorial (a : MultiIndex n)) *
        (AddMonoidAlgebra.coeff (c • (p : MvPolynomial (Fin n) ℝ)) (a : MultiIndex n)) =
      c *
        (Real.sqrt (multiFactorial (a : MultiIndex n)) *
          (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)))
    rw [AddMonoidAlgebra.coeff_smul_apply]
    change
      Real.sqrt (multiFactorial (a : MultiIndex n)) *
        (c * (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n))) =
      c *
        (Real.sqrt (multiFactorial (a : MultiIndex n)) *
          (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)))
    ring

@[simp] theorem coefficientEmbedding_apply (n m : ℕ)
    (p : Homogeneous n m) (a : DegreeIndex n m) :
    coefficientEmbedding n m p a =
      Real.sqrt (multiFactorial (a : MultiIndex n)) *
        (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) := rfl

theorem coefficientEmbedding_injective (n m : ℕ) :
    Function.Injective (coefficientEmbedding n m) := by
  intro p q hp
  apply Subtype.ext
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree = m
  · have hamem : a ∈ degreeIndices n m :=
      (mem_degreeIndices a).mpr ha
    let b : DegreeIndex n m := ⟨a, hamem⟩
    have hcoord := congrArg
      (fun v : CoefficientSpace n m => v b) hp
    have hroot : Real.sqrt (multiFactorial a) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (multiFactorial_pos a))
    apply mul_left_cancel₀ hroot
    exact hcoord
  · rw [MvPolynomial.IsHomogeneous.coeff_eq_zero p.property ha,
      MvPolynomial.IsHomogeneous.coeff_eq_zero q.property ha]

def harmonicCoefficientEmbedding (n m : ℕ) :
    SpherePacking.harmonicHomogeneousSubmodule n m →ₗ[ℝ]
      CoefficientSpace n m :=
  (coefficientEmbedding n m).comp
    (Submodule.inclusion
      (show SpherePacking.harmonicHomogeneousSubmodule n m ≤
        MvPolynomial.homogeneousSubmodule (Fin n) ℝ m from inf_le_left))

theorem harmonicCoefficientEmbedding_injective (n m : ℕ) :
    Function.Injective (harmonicCoefficientEmbedding n m) := by
  exact (coefficientEmbedding_injective n m).comp
    (Submodule.inclusion_injective
      (show SpherePacking.harmonicHomogeneousSubmodule n m ≤
        MvPolynomial.homogeneousSubmodule (Fin n) ℝ m from inf_le_left))

def homogeneousInner (n m : ℕ)
    (p q : Homogeneous n m) : ℝ :=
  @inner ℝ (CoefficientSpace n m) _
    (coefficientEmbedding n m p) (coefficientEmbedding n m q)

theorem homogeneousInner_eq_sum (n m : ℕ)
    (p q : Homogeneous n m) :
    homogeneousInner n m p q =
      ∑ a : DegreeIndex n m,
        multiFactorial (a : MultiIndex n) *
          (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) *
          (AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) := by
  unfold homogeneousInner
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply, coefficientEmbedding_apply]
  apply Finset.sum_congr rfl
  intro a ha
  have hw : 0 ≤ multiFactorial (a : MultiIndex n) :=
    (multiFactorial_pos (a : MultiIndex n)).le
  calc
    (Real.sqrt (multiFactorial (a : MultiIndex n)) *
      (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n))) *
      (Real.sqrt (multiFactorial (a : MultiIndex n)) *
        (AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) (a : MultiIndex n))) =
      (Real.sqrt (multiFactorial (a : MultiIndex n)) *
        Real.sqrt (multiFactorial (a : MultiIndex n))) *
      (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) *
      (AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hw]

theorem homogeneousInner_eq_polynomialInner (n m : ℕ)
    (p q : Homogeneous n m) :
    homogeneousInner n m p q =
      polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ) := by
  classical
  rw [homogeneousInner_eq_sum]
  unfold polynomialInner
  rw [MvPolynomial.sum_def]
  change
    (∑ a : DegreeIndex n m,
      (fun b : MultiIndex n =>
        multiFactorial b *
          (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) b) *
          (AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) b))
        (a : MultiIndex n)) = _
  rw [Finset.sum_coe_sort (degreeIndices n m)
    (fun b : MultiIndex n =>
      multiFactorial b *
        (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) b) *
        (AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) b))]
  symm
  apply Finset.sum_subset
  · intro a ha
    apply (mem_degreeIndices a).mpr
    by_contra hdeg
    exact (MvPolynomial.mem_support_iff.mp ha)
      (MvPolynomial.IsHomogeneous.coeff_eq_zero p.property hdeg)
  · intro a ha hnot
    have hzero :
        (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) a) = 0 :=
      MvPolynomial.notMem_support_iff.mp hnot
    rw [hzero]
    ring

@[implicit_reducible] def homogeneousInnerCore (n m : ℕ) :
    InnerProductSpace.Core ℝ (Homogeneous n m) where
  inner p q := homogeneousInner n m p q
  conj_inner_symm p q := by
    change
      (starRingEnd ℝ)
          (@inner ℝ (CoefficientSpace n m) _
            (coefficientEmbedding n m q)
            (coefficientEmbedding n m p)) =
        @inner ℝ (CoefficientSpace n m) _
          (coefficientEmbedding n m p)
          (coefficientEmbedding n m q)
    simpa using real_inner_comm
      (coefficientEmbedding n m p) (coefficientEmbedding n m q)
  re_inner_nonneg p := by
    change
      0 ≤ @inner ℝ (CoefficientSpace n m) _
        (coefficientEmbedding n m p)
        (coefficientEmbedding n m p)
    exact real_inner_self_nonneg
  add_left p q r := by
    unfold homogeneousInner
    rw [map_add, inner_add_left]
  smul_left p q c := by
    unfold homogeneousInner
    rw [map_smul, real_inner_smul_left]
    simp
  definite p hp := by
    change
      @inner ℝ (CoefficientSpace n m) _
        (coefficientEmbedding n m p)
        (coefficientEmbedding n m p) = 0 at hp
    have hzero : coefficientEmbedding n m p = 0 :=
      (inner_self_eq_zero.mp hp)
    apply coefficientEmbedding_injective n m
    simpa using hzero

@[simp] theorem harmonicCoefficientEmbedding_apply (n m : ℕ)
    (p : SpherePacking.harmonicHomogeneousSubmodule n m)
    (a : DegreeIndex n m) :
    harmonicCoefficientEmbedding n m p a =
      Real.sqrt (multiFactorial (a : MultiIndex n)) *
        (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) := rfl

def harmonicInner (n m : ℕ)
    (p q : SpherePacking.harmonicHomogeneousSubmodule n m) : ℝ :=
  @inner ℝ (CoefficientSpace n m) _
    (harmonicCoefficientEmbedding n m p)
    (harmonicCoefficientEmbedding n m q)

theorem harmonicInner_eq_sum (n m : ℕ)
    (p q : SpherePacking.harmonicHomogeneousSubmodule n m) :
    harmonicInner n m p q =
      ∑ a : DegreeIndex n m,
        multiFactorial (a : MultiIndex n) *
          (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) *
          (AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) := by
  unfold harmonicInner
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply, harmonicCoefficientEmbedding_apply]
  apply Finset.sum_congr rfl
  intro a ha
  have hw : 0 ≤ multiFactorial (a : MultiIndex n) :=
    (multiFactorial_pos (a : MultiIndex n)).le
  calc
    (Real.sqrt (multiFactorial (a : MultiIndex n)) *
      (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n))) *
      (Real.sqrt (multiFactorial (a : MultiIndex n)) *
        (AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) (a : MultiIndex n))) =
      (Real.sqrt (multiFactorial (a : MultiIndex n)) *
        Real.sqrt (multiFactorial (a : MultiIndex n))) *
      (AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) *
      (AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hw]

theorem harmonicInner_eq_polynomialInner (n m : ℕ)
    (p q : SpherePacking.harmonicHomogeneousSubmodule n m) :
    harmonicInner n m p q =
      polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ) := by
  let hp : Homogeneous n m :=
    Submodule.inclusion
      (show SpherePacking.harmonicHomogeneousSubmodule n m ≤
        MvPolynomial.homogeneousSubmodule (Fin n) ℝ m from
        inf_le_left) p
  let hq : Homogeneous n m :=
    Submodule.inclusion
      (show SpherePacking.harmonicHomogeneousSubmodule n m ≤
        MvPolynomial.homogeneousSubmodule (Fin n) ℝ m from
        inf_le_left) q
  calc
    harmonicInner n m p q = homogeneousInner n m hp hq := by
      rw [harmonicInner_eq_sum, homogeneousInner_eq_sum]
      simp [hp, hq]
    _ = polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ) := by
      exact homogeneousInner_eq_polynomialInner n m hp hq

@[implicit_reducible] def embeddingInnerCore
    {F E : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : F →ₗ[ℝ] E) (hf : Function.Injective f) :
    InnerProductSpace.Core ℝ F where
  inner p q := @inner ℝ E _ (f p) (f q)
  conj_inner_symm p q := by
    change
      (starRingEnd ℝ) (@inner ℝ E _ (f q) (f p)) =
        @inner ℝ E _ (f p) (f q)
    simpa using real_inner_comm (f p) (f q)
  re_inner_nonneg p := by
    change 0 ≤ @inner ℝ E _ (f p) (f p)
    exact real_inner_self_nonneg
  add_left p q r := by
    change
      @inner ℝ E _ (f (p + q)) (f r) =
        @inner ℝ E _ (f p) (f r) +
          @inner ℝ E _ (f q) (f r)
    rw [map_add, inner_add_left]
  smul_left p q c := by
    change
      @inner ℝ E _ (f (c • p)) (f q) =
        (starRingEnd ℝ) c * @inner ℝ E _ (f p) (f q)
    rw [map_smul, real_inner_smul_left]
    simp
  definite p hp := by
    change @inner ℝ E _ (f p) (f p) = 0 at hp
    have hzero : f p = 0 := inner_self_eq_zero.mp hp
    apply hf
    simpa using hzero

@[implicit_reducible] def harmonicInnerCore (n m : ℕ) :
    InnerProductSpace.Core ℝ
      (SpherePacking.harmonicHomogeneousSubmodule n m) :=
  embeddingInnerCore (harmonicCoefficientEmbedding n m)
    (harmonicCoefficientEmbedding_injective n m)

theorem tangentHarmonicSubmodule_le_harmonic
    (n m : ℕ) (x : SpherePacking.Euclidean n) :
    SpherePacking.tangentHarmonicSubmodule n m x ≤
      SpherePacking.harmonicHomogeneousSubmodule n m := by
  change
    SpherePacking.harmonicHomogeneousSubmodule n m ⊓
      LinearMap.ker (SpherePacking.directionalDerivative n x) ≤
        SpherePacking.harmonicHomogeneousSubmodule n m
  exact inf_le_left

def tangentCoefficientEmbedding
    (n m : ℕ) (x : SpherePacking.Euclidean n) :
    SpherePacking.tangentHarmonicSubmodule n m x →ₗ[ℝ]
      CoefficientSpace n m :=
  (harmonicCoefficientEmbedding n m).comp
    (Submodule.inclusion
      (tangentHarmonicSubmodule_le_harmonic n m x))

theorem tangentCoefficientEmbedding_injective
    (n m : ℕ) (x : SpherePacking.Euclidean n) :
    Function.Injective (tangentCoefficientEmbedding n m x) :=
  (harmonicCoefficientEmbedding_injective n m).comp
    (Submodule.inclusion_injective
      (tangentHarmonicSubmodule_le_harmonic n m x))

theorem tangent_finiteDimensional
    (n m : ℕ) (x : SpherePacking.Euclidean n) :
    FiniteDimensional ℝ
      (SpherePacking.tangentHarmonicSubmodule n m x) :=
  FiniteDimensional.of_injective
    (tangentCoefficientEmbedding n m x)
    (tangentCoefficientEmbedding_injective n m x)

def tangentInner (n m : ℕ) (x : SpherePacking.Euclidean n)
    (p q : SpherePacking.tangentHarmonicSubmodule n m x) : ℝ :=
  @inner ℝ (CoefficientSpace n m) _
    (tangentCoefficientEmbedding n m x p)
    (tangentCoefficientEmbedding n m x q)

theorem tangentInner_eq_polynomialInner
    (n m : ℕ) (x : SpherePacking.Euclidean n)
    (p q : SpherePacking.tangentHarmonicSubmodule n m x) :
    tangentInner n m x p q =
      polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ) := by
  let hp : SpherePacking.harmonicHomogeneousSubmodule n m :=
    Submodule.inclusion
      (tangentHarmonicSubmodule_le_harmonic n m x) p
  let hq : SpherePacking.harmonicHomogeneousSubmodule n m :=
    Submodule.inclusion
      (tangentHarmonicSubmodule_le_harmonic n m x) q
  calc
    tangentInner n m x p q = harmonicInner n m hp hq := rfl
    _ = polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ) := by
      exact harmonicInner_eq_polynomialInner n m hp hq

@[implicit_reducible] def tangentInnerCore
    (n m : ℕ) (x : SpherePacking.Euclidean n) :
    InnerProductSpace.Core ℝ
      (SpherePacking.tangentHarmonicSubmodule n m x) :=
  embeddingInnerCore (tangentCoefficientEmbedding n m x)
    (tangentCoefficientEmbedding_injective n m x)

noncomputable instance instHarmonicFischerInner (n m : ℕ) :
    Inner ℝ (SpherePacking.harmonicHomogeneousSubmodule n m) :=
  ⟨harmonicInner n m⟩

noncomputable instance instHarmonicFischerCore (n m : ℕ) :
    InnerProductSpace.Core ℝ
      (SpherePacking.harmonicHomogeneousSubmodule n m) :=
  harmonicInnerCore n m

noncomputable instance instHarmonicFischerNormedAddCommGroup
    (n m : ℕ) :
    NormedAddCommGroup
      (SpherePacking.harmonicHomogeneousSubmodule n m) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ
    (SpherePacking.harmonicHomogeneousSubmodule n m)
    _ _ _ (harmonicInnerCore n m)

noncomputable instance instHarmonicFischerInnerProductSpace
    (n m : ℕ) :
    InnerProductSpace ℝ
      (SpherePacking.harmonicHomogeneousSubmodule n m) :=
  InnerProductSpace.ofCore _

noncomputable instance instTangentFischerInner
    (n m : ℕ) (x : SpherePacking.Euclidean n) :
    Inner ℝ (SpherePacking.tangentHarmonicSubmodule n m x) :=
  ⟨tangentInner n m x⟩

noncomputable instance instTangentFischerCore
    (n m : ℕ) (x : SpherePacking.Euclidean n) :
    InnerProductSpace.Core ℝ
      (SpherePacking.tangentHarmonicSubmodule n m x) :=
  tangentInnerCore n m x

noncomputable instance instTangentFischerNormedAddCommGroup
    (n m : ℕ) (x : SpherePacking.Euclidean n) :
    NormedAddCommGroup
      (SpherePacking.tangentHarmonicSubmodule n m x) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ
    (SpherePacking.tangentHarmonicSubmodule n m x)
    _ _ _ (tangentInnerCore n m x)

noncomputable instance instTangentFischerInnerProductSpace
    (n m : ℕ) (x : SpherePacking.Euclidean n) :
    InnerProductSpace ℝ
      (SpherePacking.tangentHarmonicSubmodule n m x) :=
  InnerProductSpace.ofCore _

@[simp] theorem harmonic_inner_eq (n m : ℕ)
    (p q : SpherePacking.harmonicHomogeneousSubmodule n m) :
    ⟪p, q⟫_ℝ = harmonicInner n m p q := rfl

@[simp] theorem tangent_inner_eq
    (n m : ℕ) (x : SpherePacking.Euclidean n)
    (p q : SpherePacking.tangentHarmonicSubmodule n m x) :
    ⟪p, q⟫_ℝ = tangentInner n m x p q := rfl

end Fischer

end

end SpherePacking
