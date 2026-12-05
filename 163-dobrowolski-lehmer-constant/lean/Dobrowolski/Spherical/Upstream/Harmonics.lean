import Dobrowolski.Spherical.Upstream.Fischer

/-!
Finite spherical-code estimates adapted from OpenAI's ten-proofs, MetricCodes.lean.
Revision 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6. Distributed under the Apache
License, Version 2.0. See the accompanying LICENSE file.
-/

namespace SpherePacking

noncomputable section

set_option autoImplicit false

open scoped BigOperators

def radialPolynomial (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.X i ^ 2

@[simp] theorem pderiv_radialPolynomial {n : ℕ} (i : Fin n) :
    MvPolynomial.pderiv i (radialPolynomial n) =
      2 * MvPolynomial.X i := by
  classical
  simp [radialPolynomial, Pi.single_apply]

theorem radialPolynomial_isHomogeneous (n : ℕ) :
    (radialPolynomial n).IsHomogeneous 2 := by
  unfold radialPolynomial
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  exact MvPolynomial.isHomogeneous_X_pow i 2

theorem radialPolynomial_ne_zero {n : ℕ} (hn : 0 < n) :
    radialPolynomial n ≠ 0 := by
  intro h
  have heval : (n : ℝ) = 0 := by
    have h' := congrArg
      (MvPolynomial.eval (fun _ : Fin n => (1 : ℝ))) h
    simpa [radialPolynomial] using h'
  have hn' : (n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hn
  exact hn' heval

theorem polynomialLaplacian_isHomogeneous {n m : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous m) :
    (polynomialLaplacian n p).IsHomogeneous (m - 2) := by
  rw [polynomialLaplacian_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  exact (hp.pderiv (i := i)).pderiv (i := i)

def homogeneousExponentFinset (n m : ℕ) :
    Finset (Fin n →₀ ℕ) :=
  (Finset.univ : Finset (Fin n)).finsuppAntidiag m

abbrev HomogeneousExponent (n m : ℕ) :=
  ↥(homogeneousExponentFinset n m)

@[simp] theorem homogeneousExponentFinset_card (n m : ℕ) :
    (homogeneousExponentFinset n m).card =
      (n + m - 1).choose m := by
  classical
  simpa [homogeneousExponentFinset] using
    (Finset.card_finsuppAntidiag_nat_eq_choose
      (s := (Finset.univ : Finset (Fin n))) m)

@[simp] theorem mem_homogeneousExponentFinset {n m : ℕ}
    (d : Fin n →₀ ℕ) :
    d ∈ homogeneousExponentFinset n m ↔ d.degree = m := by
  classical
  simp [homogeneousExponentFinset, Finset.mem_finsuppAntidiag,
    Finsupp.degree_eq_sum]

theorem homogeneousSubmodule_eq_supported_exponents (n m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin n) ℝ m =
      AddMonoidAlgebra.supported ℝ ℝ
        (homogeneousExponentFinset n m : Set (Fin n →₀ ℕ)) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  congr 1
  ext d
  simp

def homogeneousCoefficientEquiv (n m : ℕ) :
    (MvPolynomial.homogeneousSubmodule (Fin n) ℝ m) ≃ₗ[ℝ]
      (HomogeneousExponent n m → ℝ) :=
  (LinearEquiv.ofEq _ _
    (homogeneousSubmodule_eq_supported_exponents n m)).trans
      ((AddMonoidAlgebra.supportedEquivFinsupp
        (homogeneousExponentFinset n m : Set (Fin n →₀ ℕ))).trans
        (Finsupp.linearEquivFunOnFinite ℝ ℝ
          (HomogeneousExponent n m)))

instance homogeneousSubmodule_finiteDimensional (n m : ℕ) :
    FiniteDimensional ℝ
      (MvPolynomial.homogeneousSubmodule (Fin n) ℝ m) :=
  FiniteDimensional.of_injective
    (homogeneousCoefficientEquiv n m).toLinearMap
    (homogeneousCoefficientEquiv n m).injective

theorem finrank_homogeneousSubmodule (n m : ℕ) :
    Module.finrank ℝ
      (MvPolynomial.homogeneousSubmodule (Fin n) ℝ m) =
        (n + m - 1).choose m := by
  calc
    Module.finrank ℝ
        (MvPolynomial.homogeneousSubmodule (Fin n) ℝ m) =
        Module.finrank ℝ (HomogeneousExponent n m → ℝ) :=
      (homogeneousCoefficientEquiv n m).finrank_eq
    _ = Fintype.card (HomogeneousExponent n m) :=
      Module.finrank_pi ℝ
    _ = (homogeneousExponentFinset n m).card :=
      Fintype.card_coe _
    _ = (n + m - 1).choose m :=
      homogeneousExponentFinset_card n m

def homogeneousRadialMultiplication (n m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin n) ℝ m →ₗ[ℝ]
      MvPolynomial.homogeneousSubmodule (Fin n) ℝ (m + 2) :=
  (LinearMap.mulLeft ℝ (radialPolynomial n)).restrict
    (fun p hp => by
      simpa [Nat.add_comm] using
        (radialPolynomial_isHomogeneous n).mul hp)

@[simp] theorem homogeneousRadialMultiplication_apply (n m : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin n) ℝ m) :
    ((homogeneousRadialMultiplication n m p :
      MvPolynomial.homogeneousSubmodule (Fin n) ℝ (m + 2)) :
        MvPolynomial (Fin n) ℝ) =
      radialPolynomial n * (p : MvPolynomial (Fin n) ℝ) := rfl

theorem homogeneousRadialMultiplication_injective
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Function.Injective (homogeneousRadialMultiplication n m) := by
  intro p q hpq
  apply Subtype.ext
  have h := congrArg
    (fun r : MvPolynomial.homogeneousSubmodule (Fin n) ℝ (m + 2) =>
      (r : MvPolynomial (Fin n) ℝ)) hpq
  exact mul_left_cancel₀ (radialPolynomial_ne_zero hn) h

theorem surjective_of_injective_inner_adjoint
    {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (cE : InnerProductSpace.Core ℝ E)
    (cF : InnerProductSpace.Core ℝ F)
    (A : E →ₗ[ℝ] F) (B : F →ₗ[ℝ] E)
    (hpair : ∀ (x : F) (y : E),
      cE.inner (B x) y = cF.inner x (A y))
    (hinj : Function.Injective A) :
    Function.Surjective B := by
  let : InnerProductSpace.Core ℝ E := cE
  let : NormedAddCommGroup E :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ E :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ E)
  let : InnerProductSpace.Core ℝ F := cF
  let : NormedAddCommGroup F :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ F :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ F)
  have hadj : B = A.adjoint := by
    apply (LinearMap.eq_adjoint_iff B A).mpr
    intro x y
    change cE.inner (B x) y = cF.inner x (A y)
    exact hpair x y
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [hadj, LinearMap.finrank_range_adjoint,
    LinearMap.finrank_range_of_inj hinj]

def homogeneousLaplacian (n m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin n) ℝ (m + 2) →ₗ[ℝ]
      MvPolynomial.homogeneousSubmodule (Fin n) ℝ m :=
  LinearMap.codRestrict
    (MvPolynomial.homogeneousSubmodule (Fin n) ℝ m)
    ((polynomialLaplacian n).domRestrict
      (MvPolynomial.homogeneousSubmodule (Fin n) ℝ (m + 2)))
    (fun p => by
      change (polynomialLaplacian n
        (p : MvPolynomial (Fin n) ℝ)).IsHomogeneous m
      simpa using polynomialLaplacian_isHomogeneous
        (p : MvPolynomial (Fin n) ℝ) p.property)

@[simp] theorem homogeneousLaplacian_apply (n m : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin n) ℝ (m + 2)) :
    ((homogeneousLaplacian n m p :
      MvPolynomial.homogeneousSubmodule (Fin n) ℝ m) :
        MvPolynomial (Fin n) ℝ) =
      polynomialLaplacian n (p : MvPolynomial (Fin n) ℝ) := rfl

theorem fischer_homogeneousInner_comm (n m : ℕ)
    (p q : Fischer.Homogeneous n m) :
    Fischer.homogeneousInner n m p q =
      Fischer.homogeneousInner n m q p := by
  unfold Fischer.homogeneousInner
  exact real_inner_comm _ _

theorem fischer_homogeneousInner_radial_laplacian
    (n m : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin n) ℝ m)
    (q : MvPolynomial.homogeneousSubmodule (Fin n) ℝ (m + 2)) :
    Fischer.homogeneousInner n (m + 2)
        (homogeneousRadialMultiplication n m p) q =
      Fischer.homogeneousInner n m p
        (homogeneousLaplacian n m q) := by
  rw [Fischer.homogeneousInner_eq_polynomialInner,
    Fischer.homogeneousInner_eq_polynomialInner]
  simpa [radialPolynomial, polynomialLaplacian_apply] using
    Fischer.polynomialInner_radial_laplacian n
      (p : MvPolynomial (Fin n) ℝ)
      (q : MvPolynomial (Fin n) ℝ)

theorem homogeneousLaplacian_surjective_of_fischer_adjoint
    {n : ℕ} (hn : 0 < n) (m : ℕ)
    (hpair : ∀
      (q : MvPolynomial.homogeneousSubmodule (Fin n) ℝ (m + 2))
      (p : MvPolynomial.homogeneousSubmodule (Fin n) ℝ m),
      Fischer.homogeneousInner n m
        (homogeneousLaplacian n m q) p =
      Fischer.homogeneousInner n (m + 2)
        q (homogeneousRadialMultiplication n m p)) :
    Function.Surjective (homogeneousLaplacian n m) := by
  apply surjective_of_injective_inner_adjoint
    (Fischer.homogeneousInnerCore n m)
    (Fischer.homogeneousInnerCore n (m + 2))
    (homogeneousRadialMultiplication n m)
    (homogeneousLaplacian n m)
  · intro q p
    exact hpair q p
  · exact homogeneousRadialMultiplication_injective hn m

theorem homogeneousLaplacian_surjective
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Function.Surjective (homogeneousLaplacian n m) := by
  apply homogeneousLaplacian_surjective_of_fischer_adjoint hn m
  intro q p
  calc
    Fischer.homogeneousInner n m
        (homogeneousLaplacian n m q) p =
      Fischer.homogeneousInner n m p
        (homogeneousLaplacian n m q) :=
      fischer_homogeneousInner_comm n m
        (homogeneousLaplacian n m q) p
    _ = Fischer.homogeneousInner n (m + 2)
        (homogeneousRadialMultiplication n m p) q :=
      (fischer_homogeneousInner_radial_laplacian n m p q).symm
    _ = Fischer.homogeneousInner n (m + 2)
        q (homogeneousRadialMultiplication n m p) :=
      fischer_homogeneousInner_comm n (m + 2)
        (homogeneousRadialMultiplication n m p) q

theorem homogeneousLaplacian_ker (n m : ℕ) :
    LinearMap.ker (homogeneousLaplacian n m) =
      (LinearMap.ker (polynomialLaplacian n)).comap
        (MvPolynomial.homogeneousSubmodule
          (Fin n) ℝ (m + 2)).subtype := by
  unfold homogeneousLaplacian
  rw [LinearMap.ker_codRestrict, LinearMap.ker_domRestrict]

theorem homogeneousLaplacian_ker_map (n m : ℕ) :
    (LinearMap.ker (homogeneousLaplacian n m)).map
      (MvPolynomial.homogeneousSubmodule
        (Fin n) ℝ (m + 2)).subtype =
        harmonicHomogeneousSubmodule n (m + 2) := by
  rw [homogeneousLaplacian_ker, Submodule.map_comap_subtype]
  rfl

def harmonicHomogeneousKerEquiv (n m : ℕ) :
    harmonicHomogeneousSubmodule n (m + 2) ≃ₗ[ℝ]
      LinearMap.ker (homogeneousLaplacian n m) :=
  (LinearEquiv.ofEq _ _
    (homogeneousLaplacian_ker_map n m).symm).trans
      (Submodule.equivSubtypeMap
        (MvPolynomial.homogeneousSubmodule (Fin n) ℝ (m + 2))
        (LinearMap.ker (homogeneousLaplacian n m))).symm

instance harmonicHomogeneousSubmodule_finiteDimensional (n m : ℕ) :
    FiniteDimensional ℝ (harmonicHomogeneousSubmodule n m) :=
  FiniteDimensional.of_injective
    (Submodule.inclusion
      (show harmonicHomogeneousSubmodule n m ≤
        MvPolynomial.homogeneousSubmodule (Fin n) ℝ m from
        inf_le_left))
    (Submodule.inclusion_injective
      (show harmonicHomogeneousSubmodule n m ≤
        MvPolynomial.homogeneousSubmodule (Fin n) ℝ m from
        inf_le_left))

theorem polynomialLaplacian_eq_zero_of_isHomogeneous_le_one
    {n m : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous m) (hm : m ≤ 1) :
    polynomialLaplacian n p = 0 := by
  rw [polynomialLaplacian_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hd :
      (MvPolynomial.pderiv i p).IsHomogeneous 0 := by
    simpa [Nat.sub_eq_zero_of_le hm] using hp.pderiv (i := i)
  have hdeg :
      (MvPolynomial.pderiv i p).totalDegree = 0 :=
    (MvPolynomial.totalDegree_zero_iff_isHomogeneous
      (Fin n)).mpr hd
  have hconst :
      MvPolynomial.pderiv i p =
        MvPolynomial.C
          ((AddMonoidAlgebra.coeff (MvPolynomial.pderiv i p) 0)) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  rw [hconst, MvPolynomial.pderiv_C]

theorem harmonicHomogeneousSubmodule_eq_homogeneous_of_le_one
    {n m : ℕ} (hm : m ≤ 1) :
    harmonicHomogeneousSubmodule n m =
      MvPolynomial.homogeneousSubmodule (Fin n) ℝ m := by
  unfold harmonicHomogeneousSubmodule
  apply inf_eq_left.mpr
  intro p hp
  apply LinearMap.mem_ker.mpr
  exact polynomialLaplacian_eq_zero_of_isHomogeneous_le_one p hp hm

theorem harmonicDimension_succ_succ_add_choose
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Gegenbauer.harmonicDimension n (m + 2) + (n + m - 1).choose m =
      (n + m + 1).choose (m + 2) := by
  have hdim :
      Gegenbauer.harmonicDimension n (m + 2) =
        (n + m).choose (m + 2) +
          (n + m - 1).choose (m + 1) := by
    rw [show m + 2 = (m + 1) + 1 by omega,
      Gegenbauer.harmonicDimension_succ]
    congr 1
  have hfirst :
      (n + m + 1).choose (m + 2) =
        (n + m).choose (m + 1) +
          (n + m).choose (m + 2) := by
    simpa [Nat.add_assoc] using
      Nat.choose_succ_succ (n + m) (m + 1)
  have hsecond :
      (n + m).choose (m + 1) =
        (n + m - 1).choose m +
          (n + m - 1).choose (m + 1) := by
    calc
      (n + m).choose (m + 1) =
          ((n + m - 1) + 1).choose (m + 1) := by
            congr 1
            omega
      _ = _ := Nat.choose_succ_succ (n + m - 1) m
  rw [hdim, hfirst, hsecond]
  omega

theorem finrank_harmonicHomogeneousSubmodule_of_le_one
    {n m : ℕ} (hn : 0 < n) (hm : m ≤ 1) :
    Module.finrank ℝ (harmonicHomogeneousSubmodule n m) =
      Gegenbauer.harmonicDimension n m := by
  have heq := harmonicHomogeneousSubmodule_eq_homogeneous_of_le_one
    (n := n) hm
  calc
    Module.finrank ℝ (harmonicHomogeneousSubmodule n m) =
        Module.finrank ℝ
          (MvPolynomial.homogeneousSubmodule (Fin n) ℝ m) :=
      (LinearEquiv.ofEq _ _ heq).finrank_eq
    _ = (n + m - 1).choose m :=
      finrank_homogeneousSubmodule n m
    _ = Gegenbauer.harmonicDimension n m := by
      interval_cases m
      · simp [Gegenbauer.harmonicDimension]
      · simp [Gegenbauer.harmonicDimension, Nat.choose_one_right]
        omega

theorem finrank_harmonicHomogeneousSubmodule_succ_succ_of_surjective
    {n : ℕ} (hn : 0 < n) (m : ℕ)
    (h : Function.Surjective (homogeneousLaplacian n m)) :
    Module.finrank ℝ (harmonicHomogeneousSubmodule n (m + 2)) =
      Gegenbauer.harmonicDimension n (m + 2) := by
  have hrank :=
    (homogeneousLaplacian n m).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top] at hrank
  simp only [finrank_homogeneousSubmodule] at hrank
  have hker := (harmonicHomogeneousKerEquiv n m).finrank_eq
  have hdim := harmonicDimension_succ_succ_add_choose hn m
  have hindex : n + (m + 2) - 1 = n + m + 1 := by omega
  rw [hindex] at hrank
  omega

theorem finrank_harmonicHomogeneousSubmodule
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Module.finrank ℝ (harmonicHomogeneousSubmodule n m) =
      Gegenbauer.harmonicDimension n m := by
  cases m with
  | zero =>
      exact finrank_harmonicHomogeneousSubmodule_of_le_one hn (by omega)
  | succ m =>
      cases m with
      | zero =>
          exact finrank_harmonicHomogeneousSubmodule_of_le_one hn
            (by omega)
      | succ m =>
          exact
            finrank_harmonicHomogeneousSubmodule_succ_succ_of_surjective
              hn m (homogeneousLaplacian_surjective hn m)

@[simp] theorem polynomialLaplacian_radialPolynomial (n : ℕ) :
    polynomialLaplacian n (radialPolynomial n) =
      MvPolynomial.C (2 * (n : ℝ)) := by
  classical
  have htwo : (2 : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.C (2 : ℝ) := by
    exact (map_ofNat
      (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ) 2).symm
  simp [polynomialLaplacian_apply, pderiv_radialPolynomial, htwo]
  ring

theorem polynomialLaplacian_mul {n : ℕ}
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialLaplacian n (p * q) =
      polynomialLaplacian n p * q +
        2 * (∑ i : Fin n,
          MvPolynomial.pderiv i p * MvPolynomial.pderiv i q) +
        p * polynomialLaplacian n q := by
  classical
  simp only [polynomialLaplacian_apply]
  calc
    (∑ i : Fin n,
        MvPolynomial.pderiv i
          (MvPolynomial.pderiv i (p * q))) =
      ∑ i : Fin n,
        (MvPolynomial.pderiv i (MvPolynomial.pderiv i p) * q +
          2 * (MvPolynomial.pderiv i p *
            MvPolynomial.pderiv i q) +
          p * MvPolynomial.pderiv i
            (MvPolynomial.pderiv i q)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [MvPolynomial.pderiv_mul, map_add]
        ring
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]

theorem polynomialLaplacian_radial_mul {n m : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous m) :
    polynomialLaplacian n (radialPolynomial n * p) =
      MvPolynomial.C (2 * (2 * (m : ℝ) + n)) * p +
        radialPolynomial n * polynomialLaplacian n p := by
  classical
  have heuler :
      (∑ i : Fin n,
        MvPolynomial.X i * MvPolynomial.pderiv i p) =
        MvPolynomial.C (m : ℝ) * p := by
    simpa [nsmul_eq_mul] using hp.sum_X_mul_pderiv
  have hcross :
      (∑ i : Fin n,
        (2 * MvPolynomial.X i) * MvPolynomial.pderiv i p) =
        2 * (MvPolynomial.C (m : ℝ) * p) := by
    calc
      (∑ i : Fin n,
        (2 * MvPolynomial.X i) * MvPolynomial.pderiv i p) =
          2 * (∑ i : Fin n,
            MvPolynomial.X i * MvPolynomial.pderiv i p) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = _ := by rw [heuler]
  rw [polynomialLaplacian_mul,
    polynomialLaplacian_radialPolynomial]
  simp_rw [pderiv_radialPolynomial]
  rw [hcross]
  simp only [map_add, map_mul, map_ofNat]
  ring

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

theorem solidHarmonicAxis_polynomialLaplacian_axis_mul
    {n : ℕ} (x : Euclidean n) (p : MvPolynomial (Fin n) ℝ) :
    polynomialLaplacian n (axisPolynomial n x * p) =
      2 * directionalDerivative n x p +
        axisPolynomial n x * polynomialLaplacian n p := by
  classical
  have hcross :
      (∑ i : Fin n,
        MvPolynomial.pderiv i (axisPolynomial n x) *
          MvPolynomial.pderiv i p) =
        directionalDerivative n x p := by
    rw [directionalDerivative_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pderiv_axisPolynomial, MvPolynomial.C_mul']
  rw [polynomialLaplacian_mul,
    polynomialLaplacian_axisPolynomial, zero_mul, zero_add,
    hcross]

theorem directionalDerivative_radialPolynomial
    {n : ℕ} (x : Euclidean n) :
    directionalDerivative n x (radialPolynomial n) =
      2 * axisPolynomial n x := by
  classical
  calc
    directionalDerivative n x (radialPolynomial n) =
        ∑ i : Fin n, x i • (2 * MvPolynomial.X i) := by
          simp [directionalDerivative_apply]
    _ = 2 * (∑ i : Fin n,
          MvPolynomial.C (x i) * MvPolynomial.X i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [← MvPolynomial.C_mul']
          ring
    _ = 2 * axisPolynomial n x := rfl

theorem directionalDerivative_radial_mul
    {n : ℕ} (x : Euclidean n) (p : MvPolynomial (Fin n) ℝ) :
    directionalDerivative n x (radialPolynomial n * p) =
      2 * axisPolynomial n x * p +
        radialPolynomial n * directionalDerivative n x p := by
  rw [directionalDerivative_mul,
    directionalDerivative_radialPolynomial]

@[simp] theorem polynomialLaplacian_C_mul
    {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    polynomialLaplacian n (MvPolynomial.C c * p) =
      MvPolynomial.C c * polynomialLaplacian n p := by
  rw [MvPolynomial.C_mul', map_smul, MvPolynomial.C_mul']

@[simp] theorem directionalDerivative_C_mul
    {n : ℕ} (x : Euclidean n) (c : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    directionalDerivative n x (MvPolynomial.C c * p) =
      MvPolynomial.C c * directionalDerivative n x p := by
  rw [MvPolynomial.C_mul', map_smul, MvPolynomial.C_mul']

def harmonicAxisParameter (n k : ℕ) : ℝ :=
  (n : ℝ) + 2 * (k : ℝ)

def solidHarmonicAxisLift (n k : ℕ) (x : Euclidean n) :
    ℕ → (MvPolynomial (Fin n) ℝ →ₗ[ℝ]
      MvPolynomial (Fin n) ℝ)
  | 0 => LinearMap.id
  | 1 =>
      LinearMap.mulLeft ℝ
        (MvPolynomial.C (harmonicAxisParameter n k - 2) *
          axisPolynomial n x)
  | r + 2 =>
      (LinearMap.mulLeft ℝ
        (MvPolynomial.C
          (2 * ((r + 1 : ℕ) : ℝ) +
            harmonicAxisParameter n k - 2) *
          axisPolynomial n x)).comp
            (solidHarmonicAxisLift n k x (r + 1)) -
      (LinearMap.mulLeft ℝ
        (MvPolynomial.C
          (((r + 1 : ℕ) : ℝ) *
            (((r + 1 : ℕ) : ℝ) +
              harmonicAxisParameter n k - 3)) *
          radialPolynomial n)).comp
            (solidHarmonicAxisLift n k x r)

@[simp] theorem solidHarmonicAxisLift_zero_apply
    (n k : ℕ) (x : Euclidean n)
    (p : MvPolynomial (Fin n) ℝ) :
    solidHarmonicAxisLift n k x 0 p = p := rfl

@[simp] theorem solidHarmonicAxisLift_one_apply
    (n k : ℕ) (x : Euclidean n)
    (p : MvPolynomial (Fin n) ℝ) :
    solidHarmonicAxisLift n k x 1 p =
      (MvPolynomial.C (harmonicAxisParameter n k - 2) *
        axisPolynomial n x) * p := rfl

@[simp] theorem solidHarmonicAxisLift_succ_succ_apply
    (n k r : ℕ) (x : Euclidean n)
    (p : MvPolynomial (Fin n) ℝ) :
    solidHarmonicAxisLift n k x (r + 2) p =
      (MvPolynomial.C
        (2 * ((r + 1 : ℕ) : ℝ) +
          harmonicAxisParameter n k - 2) *
        axisPolynomial n x) *
          solidHarmonicAxisLift n k x (r + 1) p -
      (MvPolynomial.C
        (((r + 1 : ℕ) : ℝ) *
          (((r + 1 : ℕ) : ℝ) +
            harmonicAxisParameter n k - 3)) *
        radialPolynomial n) *
          solidHarmonicAxisLift n k x r p := rfl

theorem solidHarmonicAxisLift_isHomogeneous
    {n k : ℕ} (x : Euclidean n)
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) (r : ℕ) :
    (solidHarmonicAxisLift n k x r p).IsHomogeneous (k + r) := by
  induction r using Nat.twoStepInduction with
  | zero =>
      simpa using hp
  | one =>
      rw [solidHarmonicAxisLift_one_apply]
      have haxis :=
        (MvPolynomial.isHomogeneous_C (Fin n)
          (harmonicAxisParameter n k - 2)).mul
            (axisPolynomial_isHomogeneous x)
      simpa [Nat.add_comm] using haxis.mul hp
  | more r ihr ihrs =>
      rw [solidHarmonicAxisLift_succ_succ_apply]
      apply MvPolynomial.IsHomogeneous.sub
      · have haxis :=
          (MvPolynomial.isHomogeneous_C (Fin n)
            (2 * ((r + 1 : ℕ) : ℝ) +
              harmonicAxisParameter n k - 2)).mul
                (axisPolynomial_isHomogeneous x)
        have h := haxis.mul ihrs
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · have hradial :=
          (MvPolynomial.isHomogeneous_C (Fin n)
            (((r + 1 : ℕ) : ℝ) *
              (((r + 1 : ℕ) : ℝ) +
                harmonicAxisParameter n k - 3))).mul
                  (radialPolynomial_isHomogeneous n)
        have h := hradial.mul ihr
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem fischer_harmonicInner_eq_polynomialInner
    (n k : ℕ) (p q : harmonicHomogeneousSubmodule n k) :
    Fischer.harmonicInner n k p q =
      Fischer.polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ) := by
  change
    Fischer.homogeneousInner n k
      (Submodule.inclusion
        (show harmonicHomogeneousSubmodule n k ≤
          MvPolynomial.homogeneousSubmodule (Fin n) ℝ k from
          inf_le_left) p)
      (Submodule.inclusion
        (show harmonicHomogeneousSubmodule n k ≤
          MvPolynomial.homogeneousSubmodule (Fin n) ℝ k from
          inf_le_left) q) = _
  exact Fischer.homogeneousInner_eq_polynomialInner n k _ _

theorem fischer_harmonicInner_self_nonneg
    (n k : ℕ) (p : harmonicHomogeneousSubmodule n k) :
    0 ≤ Fischer.harmonicInner n k p p := by
  unfold Fischer.harmonicInner
  exact real_inner_self_nonneg

theorem fischer_harmonicInner_self_eq_zero_iff
    (n k : ℕ) (p : harmonicHomogeneousSubmodule n k) :
    Fischer.harmonicInner n k p p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    unfold Fischer.harmonicInner at hp
    have hzero : Fischer.harmonicCoefficientEmbedding n k p = 0 :=
      inner_self_eq_zero.mp hp
    apply Fischer.harmonicCoefficientEmbedding_injective n k
    simpa using hzero
  · intro hp
    subst p
    simp [Fischer.harmonicInner]

theorem fischer_harmonicInner_comm
    (n k : ℕ) (p q : harmonicHomogeneousSubmodule n k) :
    Fischer.harmonicInner n k p q =
      Fischer.harmonicInner n k q p := by
  unfold Fischer.harmonicInner
  exact real_inner_comm _ _

theorem directionalDerivative_eq_zero_of_isHomogeneous_zero
    {n : ℕ} (x : Euclidean n)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous 0) :
    directionalDerivative n x p = 0 := by
  have hdeg : p.totalDegree = 0 :=
    (MvPolynomial.totalDegree_zero_iff_isHomogeneous
      (Fin n)).mpr hp
  have hconst : p = MvPolynomial.C ((AddMonoidAlgebra.coeff p 0)) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  rw [hconst, directionalDerivative_apply]
  simp

theorem fischer_polynomialInner_zero_right
    (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    Fischer.polynomialInner n p 0 = 0 := by
  simp [Fischer.polynomialInner]

theorem fischer_polynomialInner_sub_left
    (n : ℕ) (p q r : MvPolynomial (Fin n) ℝ) :
    Fischer.polynomialInner n (p - q) r =
      Fischer.polynomialInner n p r -
        Fischer.polynomialInner n q r := by
  rw [sub_eq_add_neg, Fischer.polynomialInner_add_left]
  have hneg :
      Fischer.polynomialInner n (-q) r =
        -Fischer.polynomialInner n q r := by
    simpa using Fischer.polynomialInner_smul_left n (-1 : ℝ) q r
  rw [hneg]
  ring

theorem fischer_polynomialInner_radial_harmonic
    {n k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (q : harmonicHomogeneousSubmodule n k) :
    Fischer.polynomialInner n
      (radialPolynomial n * p)
      (q : MvPolynomial (Fin n) ℝ) = 0 := by
  unfold radialPolynomial
  rw [Fischer.polynomialInner_radial_laplacian]
  have hq := (mem_harmonicHomogeneousSubmodule
    (q : MvPolynomial (Fin n) ℝ)).mp q.property
  rw [hq.2]
  exact fischer_polynomialInner_zero_right n p

theorem polynomialLaplacian_axis_mul_for_tangent
    {n : ℕ} (x : Euclidean n) (p : MvPolynomial (Fin n) ℝ) :
    polynomialLaplacian n (axisPolynomial n x * p) =
      2 * directionalDerivative n x p +
        axisPolynomial n x * polynomialLaplacian n p := by
  rw [polynomialLaplacian_mul,
    polynomialLaplacian_axisPolynomial]
  simp only [zero_mul, zero_add, pderiv_axisPolynomial]
  rw [directionalDerivative_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  exact MvPolynomial.C_mul'

def harmonicAxisProjectionDenominator (n k : ℕ) : ℝ :=
  2 * (k : ℝ) + (n : ℝ)

theorem harmonicAxisProjectionDenominator_pos
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < harmonicAxisProjectionDenominator n k := by
  unfold harmonicAxisProjectionDenominator
  positivity

def harmonicAxisProjectionOperator
    (n k : ℕ) (x : Euclidean n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ]
      MvPolynomial (Fin n) ℝ :=
  LinearMap.mulLeft ℝ (axisPolynomial n x) -
    (harmonicAxisProjectionDenominator n k)⁻¹ •
      (LinearMap.mulLeft ℝ (radialPolynomial n)).comp
        (directionalDerivative n x)

@[simp] theorem harmonicAxisProjectionOperator_apply
    (n k : ℕ) (x : Euclidean n)
    (p : MvPolynomial (Fin n) ℝ) :
    harmonicAxisProjectionOperator n k x p =
      axisPolynomial n x * p -
        (harmonicAxisProjectionDenominator n k)⁻¹ •
          (radialPolynomial n * directionalDerivative n x p) := by
  rfl

theorem harmonicAxisProjectionOperator_mem_harmonic
    {n : ℕ} (hn : 0 < n) (k : ℕ) (x : Euclidean n)
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ harmonicHomogeneousSubmodule n (k + 1)) :
    harmonicAxisProjectionOperator n k x p ∈
      harmonicHomogeneousSubmodule n (k + 2) := by
  have hp' := (mem_harmonicHomogeneousSubmodule p).mp hp
  have hplap : polynomialLaplacian n p = 0 := by
    simpa only [polynomialLaplacian_apply] using hp'.2
  have hdmem := directionalDerivative_mem_harmonic x hp
  have hd' := (mem_harmonicHomogeneousSubmodule
    (directionalDerivative n x p)).mp hdmem
  have hdlap :
      polynomialLaplacian n (directionalDerivative n x p) = 0 := by
    simpa only [polynomialLaplacian_apply] using hd'.2
  apply (mem_harmonicHomogeneousSubmodule
    (harmonicAxisProjectionOperator n k x p)).mpr
  constructor
  · rw [harmonicAxisProjectionOperator_apply]
    change
      axisPolynomial n x * p -
        (harmonicAxisProjectionDenominator n k)⁻¹ •
          (radialPolynomial n * directionalDerivative n x p) ∈
        MvPolynomial.homogeneousSubmodule (Fin n) ℝ (k + 2)
    apply (MvPolynomial.homogeneousSubmodule
      (Fin n) ℝ (k + 2)).sub_mem
    · have hindex : 1 + (k + 1) = k + 2 := by omega
      rw [← hindex]
      exact (axisPolynomial_isHomogeneous x).mul hp'.1
    · apply (MvPolynomial.homogeneousSubmodule
        (Fin n) ℝ (k + 2)).smul_mem
      simpa [Nat.add_assoc, Nat.add_comm] using
        (radialPolynomial_isHomogeneous n).mul hd'.1
  · rw [← polynomialLaplacian_apply,
      harmonicAxisProjectionOperator_apply,
      map_sub, map_smul,
      polynomialLaplacian_axis_mul_for_tangent,
      polynomialLaplacian_radial_mul _ hd'.1,
      hplap, hdlap]
    simp only [mul_zero, add_zero]
    have htwo : (2 : MvPolynomial (Fin n) ℝ) =
        MvPolynomial.C (2 : ℝ) := by
      exact (map_ofNat
        (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ) 2).symm
    rw [htwo, MvPolynomial.C_mul', MvPolynomial.C_mul', smul_smul]
    have hden : harmonicAxisProjectionDenominator n k ≠ 0 :=
      ne_of_gt (harmonicAxisProjectionDenominator_pos hn k)
    have hscalar :
        (harmonicAxisProjectionDenominator n k)⁻¹ *
          (2 * (2 * (k : ℝ) + n)) = (2 : ℝ) := by
      unfold harmonicAxisProjectionDenominator at hden ⊢
      field_simp
    rw [hscalar, sub_self]

def harmonicAxisLift
    {n : ℕ} (hn : 0 < n) (k : ℕ) (x : Euclidean n) :
    harmonicHomogeneousSubmodule n (k + 1) →ₗ[ℝ]
      harmonicHomogeneousSubmodule n (k + 2) :=
  (harmonicAxisProjectionOperator n k x).restrict
    (fun _ hp => harmonicAxisProjectionOperator_mem_harmonic
      hn k x hp)

@[simp] theorem harmonicAxisLift_apply
    {n : ℕ} (hn : 0 < n) (k : ℕ) (x : Euclidean n)
    (p : harmonicHomogeneousSubmodule n (k + 1)) :
    ((harmonicAxisLift hn k x p :
      harmonicHomogeneousSubmodule n (k + 2)) :
        MvPolynomial (Fin n) ℝ) =
      harmonicAxisProjectionOperator n k x
        (p : MvPolynomial (Fin n) ℝ) := rfl

theorem harmonicAxisLift_fischer_adjoint
    {n : ℕ} (hn : 0 < n) (k : ℕ) (x : Euclidean n)
    (p : harmonicHomogeneousSubmodule n (k + 1))
    (q : harmonicHomogeneousSubmodule n (k + 2)) :
    Fischer.harmonicInner n (k + 2)
        (harmonicAxisLift hn k x p) q =
      Fischer.harmonicInner n (k + 1) p
        (harmonicDirectionalDerivative n (k + 1) x q) := by
  calc
    Fischer.harmonicInner n (k + 2)
        (harmonicAxisLift hn k x p) q =
      Fischer.polynomialInner n
        (harmonicAxisProjectionOperator n k x
          (p : MvPolynomial (Fin n) ℝ))
        (q : MvPolynomial (Fin n) ℝ) := by
        rw [fischer_harmonicInner_eq_polynomialInner]
        rfl
    _ = Fischer.polynomialInner n
        (axisPolynomial n x *
          (p : MvPolynomial (Fin n) ℝ))
        (q : MvPolynomial (Fin n) ℝ) := by
        rw [harmonicAxisProjectionOperator_apply,
          fischer_polynomialInner_sub_left,
          Fischer.polynomialInner_smul_left,
          fischer_polynomialInner_radial_harmonic
            (directionalDerivative n x
              (p : MvPolynomial (Fin n) ℝ)) q,
          mul_zero, sub_zero]
    _ = Fischer.polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (directionalDerivative n x
          (q : MvPolynomial (Fin n) ℝ)) :=
      Fischer.polynomialInner_axis_directional n x
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ)
    _ = Fischer.harmonicInner n (k + 1) p
        (harmonicDirectionalDerivative n (k + 1) x q) := by
        rw [fischer_harmonicInner_eq_polynomialInner]
        rfl

theorem harmonicAxisProjectionOperator_pair_axis
    {n : ℕ} (k : ℕ) (x : Euclidean n)
    (hx : ‖x‖ = 1)
    (p : harmonicHomogeneousSubmodule n (k + 1)) :
    Fischer.polynomialInner n
        (harmonicAxisProjectionOperator n k x
          (p : MvPolynomial (Fin n) ℝ))
        (axisPolynomial n x *
          (p : MvPolynomial (Fin n) ℝ)) =
      Fischer.harmonicInner n (k + 1) p p +
        (1 - 2 * (harmonicAxisProjectionDenominator n k)⁻¹) *
          Fischer.harmonicInner n k
            (harmonicDirectionalDerivative n k x p)
            (harmonicDirectionalDerivative n k x p) := by
  let dp := harmonicDirectionalDerivative n k x p
  have hself :
      Fischer.polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (p : MvPolynomial (Fin n) ℝ) =
          Fischer.harmonicInner n (k + 1) p p :=
    (fischer_harmonicInner_eq_polynomialInner
      n (k + 1) p p).symm
  have hdself :
      Fischer.polynomialInner n
        (directionalDerivative n x
          (p : MvPolynomial (Fin n) ℝ))
        (directionalDerivative n x
          (p : MvPolynomial (Fin n) ℝ)) =
          Fischer.harmonicInner n k dp dp := by
    exact (fischer_harmonicInner_eq_polynomialInner n k dp dp).symm
  have haxis :
      Fischer.polynomialInner n
        (axisPolynomial n x *
          (p : MvPolynomial (Fin n) ℝ))
        (axisPolynomial n x *
          (p : MvPolynomial (Fin n) ℝ)) =
        Fischer.harmonicInner n (k + 1) p p +
          Fischer.harmonicInner n k dp dp := by
    rw [Fischer.polynomialInner_axis_directional,
      directionalDerivative_mul,
      directionalDerivative_axisPolynomial_self x hx,
      one_mul,
      Fischer.polynomialInner_add_right]
    rw [Fischer.polynomialInner_comm n
      (p : MvPolynomial (Fin n) ℝ)
      (axisPolynomial n x *
        directionalDerivative n x
          (p : MvPolynomial (Fin n) ℝ)),
      Fischer.polynomialInner_axis_directional,
      hself, hdself]
  have hplap :
      polynomialLaplacian n
        (p : MvPolynomial (Fin n) ℝ) = 0 := by
    have hp := (mem_harmonicHomogeneousSubmodule
      (p : MvPolynomial (Fin n) ℝ)).mp p.property
    simpa only [polynomialLaplacian_apply] using hp.2
  have hrad :
      Fischer.polynomialInner n
        (radialPolynomial n * directionalDerivative n x
          (p : MvPolynomial (Fin n) ℝ))
        (axisPolynomial n x *
          (p : MvPolynomial (Fin n) ℝ)) =
        2 * Fischer.harmonicInner n k dp dp := by
    unfold radialPolynomial
    rw [Fischer.polynomialInner_radial_laplacian]
    rw [← polynomialLaplacian_apply,
      polynomialLaplacian_axis_mul_for_tangent,
      hplap, mul_zero, add_zero]
    have htwo : (2 : MvPolynomial (Fin n) ℝ) =
        MvPolynomial.C (2 : ℝ) := by
      exact (map_ofNat
        (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ) 2).symm
    rw [htwo, MvPolynomial.C_mul',
      Fischer.polynomialInner_smul_right, hdself]
  rw [harmonicAxisProjectionOperator_apply,
    fischer_polynomialInner_sub_left,
    Fischer.polynomialInner_smul_left,
    haxis, hrad]
  change
    Fischer.harmonicInner n (k + 1) p p +
        Fischer.harmonicInner n k dp dp -
        (harmonicAxisProjectionDenominator n k)⁻¹ *
          (2 * Fischer.harmonicInner n k dp dp) = _
  dsimp only [dp]
  ring

theorem harmonicAxisProjection_correction_nonneg
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    0 ≤ 1 - 2 * (harmonicAxisProjectionDenominator n k)⁻¹ := by
  have hnreal : (2 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hkreal : 0 ≤ (k : ℝ) := by positivity
  have hden :
      (2 : ℝ) ≤ harmonicAxisProjectionDenominator n k := by
    unfold harmonicAxisProjectionDenominator
    nlinarith
  have hpos := harmonicAxisProjectionDenominator_pos
    (show 0 < n by omega) k
  apply sub_nonneg.mpr
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ hpos).mpr
  nlinarith

theorem harmonicAxisLift_injective
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (x : Euclidean n) (hx : ‖x‖ = 1) :
    Function.Injective
      (harmonicAxisLift (show 0 < n by omega) k x) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  have hpoly :
      harmonicAxisProjectionOperator n k x
        (p : MvPolynomial (Fin n) ℝ) = 0 := by
    have hz := congrArg
      (fun q : harmonicHomogeneousSubmodule n (k + 2) =>
        (q : MvPolynomial (Fin n) ℝ)) hp
    simpa using hz
  have hzero :
      Fischer.polynomialInner n
        (harmonicAxisProjectionOperator n k x
          (p : MvPolynomial (Fin n) ℝ))
        (axisPolynomial n x *
          (p : MvPolynomial (Fin n) ℝ)) = 0 := by
    rw [hpoly]
    simp [Fischer.polynomialInner]
  have hidentity :=
    harmonicAxisProjectionOperator_pair_axis k x hx p
  rw [hzero] at hidentity
  have hpnonneg :=
    fischer_harmonicInner_self_nonneg n (k + 1) p
  have hdnonneg := fischer_harmonicInner_self_nonneg n k
    (harmonicDirectionalDerivative n k x p)
  have hc := harmonicAxisProjection_correction_nonneg hn k
  have hproduct := mul_nonneg hc hdnonneg
  have hpzero : Fischer.harmonicInner n (k + 1) p p = 0 := by
    nlinarith
  exact (fischer_harmonicInner_self_eq_zero_iff
    n (k + 1) p).mp hpzero

theorem harmonicDirectionalDerivative_surjective_succ
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (x : Euclidean n) (hx : ‖x‖ = 1) :
    Function.Surjective
      (harmonicDirectionalDerivative n (k + 1) x) := by
  apply surjective_of_injective_inner_adjoint
    (Fischer.harmonicInnerCore n (k + 1))
    (Fischer.harmonicInnerCore n (k + 2))
    (harmonicAxisLift (show 0 < n by omega) k x)
    (harmonicDirectionalDerivative n (k + 1) x)
  · intro q p
    change
      Fischer.harmonicInner n (k + 1)
          (harmonicDirectionalDerivative n (k + 1) x q) p =
        Fischer.harmonicInner n (k + 2) q
          (harmonicAxisLift (show 0 < n by omega) k x p)
    calc
      Fischer.harmonicInner n (k + 1)
          (harmonicDirectionalDerivative n (k + 1) x q) p =
        Fischer.harmonicInner n (k + 1) p
          (harmonicDirectionalDerivative n (k + 1) x q) :=
        fischer_harmonicInner_comm n (k + 1)
          (harmonicDirectionalDerivative n (k + 1) x q) p
      _ = Fischer.harmonicInner n (k + 2)
          (harmonicAxisLift (show 0 < n by omega) k x p) q :=
        (harmonicAxisLift_fischer_adjoint
          (show 0 < n by omega) k x p q).symm
      _ = Fischer.harmonicInner n (k + 2) q
          (harmonicAxisLift (show 0 < n by omega) k x p) :=
        fischer_harmonicInner_comm n (k + 2)
          (harmonicAxisLift (show 0 < n by omega) k x p) q
  · exact harmonicAxisLift_injective hn k x hx

theorem harmonicDirectionalDerivative_surjective
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (x : Euclidean n) (hx : ‖x‖ = 1) :
    Function.Surjective (harmonicDirectionalDerivative n k x) := by
  cases k with
  | zero =>
      intro p
      have hp := (mem_harmonicHomogeneousSubmodule
        (p : MvPolynomial (Fin n) ℝ)).mp p.property
      have hplap :
          polynomialLaplacian n
            (p : MvPolynomial (Fin n) ℝ) = 0 := by
        simpa only [polynomialLaplacian_apply] using hp.2
      have hpderiv :
          directionalDerivative n x
            (p : MvPolynomial (Fin n) ℝ) = 0 :=
        directionalDerivative_eq_zero_of_isHomogeneous_zero
          x (p : MvPolynomial (Fin n) ℝ) hp.1
      have haxis :
          axisPolynomial n x *
            (p : MvPolynomial (Fin n) ℝ) ∈
              harmonicHomogeneousSubmodule n 1 := by
        apply (mem_harmonicHomogeneousSubmodule
          (axisPolynomial n x *
            (p : MvPolynomial (Fin n) ℝ))).mpr
        constructor
        · simpa using (axisPolynomial_isHomogeneous x).mul hp.1
        · rw [← polynomialLaplacian_apply,
            polynomialLaplacian_axis_mul_for_tangent,
            hpderiv, hplap]
          simp
      refine ⟨⟨axisPolynomial n x *
        (p : MvPolynomial (Fin n) ℝ), haxis⟩, ?_⟩
      apply Subtype.ext
      change
        directionalDerivative n x
          (axisPolynomial n x *
            (p : MvPolynomial (Fin n) ℝ)) =
          (p : MvPolynomial (Fin n) ℝ)
      rw [directionalDerivative_mul,
        directionalDerivative_axisPolynomial_self x hx,
        hpderiv]
      simp
  | succ k =>
      exact harmonicDirectionalDerivative_surjective_succ
        hn k x hx

instance tangentHarmonicSubmodule_finiteDimensional
    (n k : ℕ) (x : Euclidean n) :
    FiniteDimensional ℝ (tangentHarmonicSubmodule n k x) :=
  Fischer.tangent_finiteDimensional n k x

theorem harmonicDirectionalDerivative_ker
    (n k : ℕ) (x : Euclidean n) :
    LinearMap.ker (harmonicDirectionalDerivative n k x) =
      (LinearMap.ker (directionalDerivative n x)).comap
        (harmonicHomogeneousSubmodule n (k + 1)).subtype := by
  unfold harmonicDirectionalDerivative
  rw [LinearMap.ker_restrict]

theorem harmonicDirectionalDerivative_ker_map
    (n k : ℕ) (x : Euclidean n) :
    (LinearMap.ker (harmonicDirectionalDerivative n k x)).map
      (harmonicHomogeneousSubmodule n (k + 1)).subtype =
        tangentHarmonicSubmodule n (k + 1) x := by
  rw [harmonicDirectionalDerivative_ker,
    Submodule.map_comap_subtype]
  rfl

def tangentHarmonicKerEquiv
    (n k : ℕ) (x : Euclidean n) :
    tangentHarmonicSubmodule n (k + 1) x ≃ₗ[ℝ]
      LinearMap.ker (harmonicDirectionalDerivative n k x) :=
  (LinearEquiv.ofEq _ _
    (harmonicDirectionalDerivative_ker_map n k x).symm).trans
      (Submodule.equivSubtypeMap
        (harmonicHomogeneousSubmodule n (k + 1))
        (LinearMap.ker (harmonicDirectionalDerivative n k x))).symm

theorem tangentHarmonicSubmodule_zero_eq_harmonic
    (n : ℕ) (x : Euclidean n) :
    tangentHarmonicSubmodule n 0 x =
      harmonicHomogeneousSubmodule n 0 := by
  unfold tangentHarmonicSubmodule
  apply inf_eq_left.mpr
  intro p hp
  apply LinearMap.mem_ker.mpr
  have hp' := (mem_harmonicHomogeneousSubmodule p).mp hp
  exact directionalDerivative_eq_zero_of_isHomogeneous_zero
    x p hp'.1

theorem finrank_tangentHarmonicSubmodule
    {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    (x : Euclidean n) (hx : ‖x‖ = 1) :
    Module.finrank ℝ (tangentHarmonicSubmodule n k x) =
      Gegenbauer.fibreDimension n k := by
  have hnpos : 0 < n := by omega
  cases k with
  | zero =>
      calc
        Module.finrank ℝ
            (tangentHarmonicSubmodule n 0 x) =
          Module.finrank ℝ
            (harmonicHomogeneousSubmodule n 0) :=
          (LinearEquiv.ofEq _ _
            (tangentHarmonicSubmodule_zero_eq_harmonic n x)).finrank_eq
        _ = Gegenbauer.harmonicDimension n 0 :=
          finrank_harmonicHomogeneousSubmodule hnpos 0
        _ = Gegenbauer.fibreDimension n 0 := by
          simp [Gegenbauer.fibreDimension]
  | succ k =>
      have hsurj := harmonicDirectionalDerivative_surjective
        (show 2 ≤ n by omega) k x hx
      have hrank := LinearMap.finrank_range_add_finrank_ker
        (harmonicDirectionalDerivative n k x)
      rw [LinearMap.range_eq_top.mpr hsurj,
        finrank_top] at hrank
      rw [finrank_harmonicHomogeneousSubmodule hnpos k,
        finrank_harmonicHomogeneousSubmodule hnpos (k + 1)] at hrank
      have hker := (tangentHarmonicKerEquiv n k x).finrank_eq
      have hbranch := Gegenbauer.harmonicDimension_branch_step
        (n := n - 1) (show 2 ≤ n - 1 by omega) k
      have hshift : n - 1 + 1 = n := by omega
      rw [hshift] at hbranch
      change
        Module.finrank ℝ
          (tangentHarmonicSubmodule n (k + 1) x) =
            Gegenbauer.harmonicDimension (n - 1) (k + 1)
      omega

theorem finiteHilbertSchmidtKernel_finset_sum
    {α ι F E : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ F)
    (C : Finset α) (A : α → F →ₗ[ℝ] E) :
    finiteHilbertSchmidtKernel b
      (fun _ : Unit => ∑ x ∈ C, A x) () () =
      ∑ x ∈ C, ∑ y ∈ C, finiteHilbertSchmidtKernel b A x y := by
  classical
  unfold finiteHilbertSchmidtKernel
  simp_rw [LinearMap.sum_apply, sum_inner, inner_sum]
  calc
    (∑ i : ι, ∑ x ∈ C, ∑ y ∈ C,
      ⟪A x (b i), A y (b i)⟫_ℝ) =
        ∑ x ∈ C, ∑ i : ι, ∑ y ∈ C,
          ⟪A x (b i), A y (b i)⟫_ℝ := by
            rw [Finset.sum_comm]
    _ = ∑ x ∈ C, ∑ y ∈ C, ∑ i : ι,
          ⟪A x (b i), A y (b i)⟫_ℝ := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.sum_comm]

theorem trace_sq_le_finiteHilbertSchmidtKernel
    {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (b : OrthonormalBasis ι ℝ E) (T : E →ₗ[ℝ] E) :
    (T.trace ℝ E) ^ 2 ≤
      (Fintype.card ι : ℝ) *
        finiteHilbertSchmidtKernel b (fun _ : Unit => T) () () := by
  classical
  rw [LinearMap.trace_eq_sum_inner T b]
  unfold finiteHilbertSchmidtKernel
  have hcs :=
    Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset ι)
      (fun _ : ι => (1 : ℝ))
      (fun i : ι => ⟪b i, T (b i)⟫_ℝ)
  calc
    (∑ i : ι, ⟪b i, T (b i)⟫_ℝ) ^ 2 ≤
        (Fintype.card ι : ℝ) *
          ∑ i : ι, ⟪b i, T (b i)⟫_ℝ ^ 2 := by
      simpa using hcs
    _ ≤ (Fintype.card ι : ℝ) *
          ∑ i : ι, ⟪T (b i), T (b i)⟫_ℝ := by
      apply mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
      have hi := real_inner_mul_inner_self_le (b i) (T (b i))
      simpa [pow_two] using hi

theorem finiteHilbertSchmidt_trace_cauchy
    {α ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (b : OrthonormalBasis ι ℝ E)
    (C : Finset α) (A : α → E →ₗ[ℝ] E) :
    (∑ x ∈ C, (A x).trace ℝ E) ^ 2 ≤
      (Fintype.card ι : ℝ) *
        ∑ x ∈ C, ∑ y ∈ C,
          finiteHilbertSchmidtKernel b A x y := by
  have h := trace_sq_le_finiteHilbertSchmidtKernel b (∑ x ∈ C, A x)
  rw [map_sum, finiteHilbertSchmidtKernel_finset_sum b C A] at h
  exact h

theorem isometric_projection_trace
    {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    (f : F →ₗᵢ[ℝ] E) :
    ((f.toLinearMap ∘ₗ f.adjoint).trace ℝ E) =
      (Module.finrank ℝ F : ℝ) := by
  calc
    ((f.toLinearMap ∘ₗ f.adjoint).trace ℝ E) =
        ((f.adjoint ∘ₗ f.toLinearMap).trace ℝ F) :=
      (LinearMap.trace_comp_comm' f.toLinearMap f.adjoint).symm
    _ = (LinearMap.id.trace ℝ F) := by
      rw [f.adjoint_comp_self']
    _ = (Module.finrank ℝ F : ℝ) :=
      LinearMap.trace_id ℝ F

theorem isometric_mixed_gram_trace_cauchy
    {α ι F E : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis ι ℝ E)
    (C : Finset α) (f : α → F →ₗᵢ[ℝ] E) :
    ((C.card : ℝ) * (Module.finrank ℝ F : ℝ)) ^ 2 ≤
      (Fintype.card ι : ℝ) *
        ∑ x ∈ C, ∑ y ∈ C,
          mixedHilbertSchmidtKernel b
            (fun z => (f z).toLinearMap)
            (fun z => (f z).toLinearMap) x y := by
  have h := finiteHilbertSchmidt_trace_cauchy b C
    (fun x => (f x).toLinearMap ∘ₗ (f x).adjoint)
  simp_rw [isometric_projection_trace] at h
  simpa [mixedHilbertSchmidtKernel] using h

end

end SpherePacking
