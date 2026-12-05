import Dobrowolski.Spherical.Upstream.Channels

/-!
Finite spherical-code estimates adapted from OpenAI's ten-proofs, MetricCodes.lean.
Revision 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6. Distributed under the Apache
License, Version 2.0. See the accompanying LICENSE file.
-/

namespace SpherePacking

noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
namespace HarmonicCoordinateOperators

abbrev HarmonicSpace (n m : ℕ) :=
  SpherePacking.harmonicHomogeneousSubmodule n m

abbrev CoordinateHarmonicSpace (n m : ℕ) :=
  PiLp 2 (fun _ : Fin n => HarmonicSpace n m)

def coordinateAxis (n : ℕ) (j : Fin n) : SpherePacking.Euclidean n :=
  EuclideanSpace.single j (1 : ℝ)

@[simp] theorem axisPolynomial_coordinateAxis
    (n : ℕ) (j : Fin n) :
    SpherePacking.axisPolynomial n (coordinateAxis n j) =
      (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) := by
  classical
  simp [SpherePacking.axisPolynomial, coordinateAxis,
    EuclideanSpace.single, PiLp.single_apply]

@[simp] theorem directionalDerivative_coordinateAxis
    (n : ℕ) (j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    SpherePacking.directionalDerivative n (coordinateAxis n j) p =
      MvPolynomial.pderiv j p := by
  classical
  simp [SpherePacking.directionalDerivative_apply, coordinateAxis,
    EuclideanSpace.single, PiLp.single_apply]

def harmonicCoordinateDerivative
    (n m : ℕ) (j : Fin n) :
    HarmonicSpace n (m + 1) →ₗ[ℝ] HarmonicSpace n m :=
  SpherePacking.harmonicDirectionalDerivative n m (coordinateAxis n j)

@[simp] theorem harmonicCoordinateDerivative_apply
    (n m : ℕ) (j : Fin n)
    (p : HarmonicSpace n (m + 1)) :
    ((harmonicCoordinateDerivative n m j p : HarmonicSpace n m) :
      MvPolynomial (Fin n) ℝ) =
        MvPolynomial.pderiv j
          (p : MvPolynomial (Fin n) ℝ) := by
  change
    SpherePacking.directionalDerivative n (coordinateAxis n j)
      (p : MvPolynomial (Fin n) ℝ) = _
  exact directionalDerivative_coordinateAxis n j p

def harmonicGradient (n m : ℕ) :
    HarmonicSpace n (m + 1) →ₗ[ℝ]
      CoordinateHarmonicSpace n m where
  toFun p :=
    WithLp.toLp 2 fun j : Fin n =>
      harmonicCoordinateDerivative n m j p
  map_add' p q := by
    apply PiLp.ext
    intro j
    exact (harmonicCoordinateDerivative n m j).map_add p q
  map_smul' c p := by
    apply PiLp.ext
    intro j
    exact (harmonicCoordinateDerivative n m j).map_smul c p

theorem harmonicGradient_inner
    (n m : ℕ)
    (p q : HarmonicSpace n (m + 1)) :
    ⟪harmonicGradient n m p,
      harmonicGradient n m q⟫_ℝ =
      ((m + 1 : ℕ) : ℝ) * ⟪p, q⟫_ℝ := by
  classical
  have hcoord (j : Fin n) :
      ⟪harmonicCoordinateDerivative n m j p,
        harmonicCoordinateDerivative n m j q⟫_ℝ =
        SpherePacking.Fischer.polynomialInner n
          (MvPolynomial.pderiv j
            (p : MvPolynomial (Fin n) ℝ))
          (MvPolynomial.pderiv j
            (q : MvPolynomial (Fin n) ℝ)) := by
    rw [SpherePacking.Fischer.harmonic_inner_eq,
      SpherePacking.Fischer.harmonicInner_eq_polynomialInner,
      harmonicCoordinateDerivative_apply,
      harmonicCoordinateDerivative_apply]
  have hpq :
      ⟪p, q⟫_ℝ =
        SpherePacking.Fischer.polynomialInner n
          (p : MvPolynomial (Fin n) ℝ)
          (q : MvPolynomial (Fin n) ℝ) := by
    rw [SpherePacking.Fischer.harmonic_inner_eq,
      SpherePacking.Fischer.harmonicInner_eq_polynomialInner]
  rw [PiLp.inner_apply]
  change
    (∑ j : Fin n,
      ⟪harmonicCoordinateDerivative n m j p,
        harmonicCoordinateDerivative n m j q⟫_ℝ) =
      ((m + 1 : ℕ) : ℝ) * ⟪p, q⟫_ℝ
  calc
    (∑ j : Fin n,
      ⟪harmonicCoordinateDerivative n m j p,
        harmonicCoordinateDerivative n m j q⟫_ℝ) =
      ∑ j : Fin n,
        SpherePacking.Fischer.polynomialInner n
          (MvPolynomial.pderiv j
            (p : MvPolynomial (Fin n) ℝ))
          (MvPolynomial.pderiv j
            (q : MvPolynomial (Fin n) ℝ)) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hcoord j
    _ =
      ∑ j : Fin n,
        SpherePacking.Fischer.polynomialInner n
          (p : MvPolynomial (Fin n) ℝ)
          (MvPolynomial.X j *
            MvPolynomial.pderiv j
              (q : MvPolynomial (Fin n) ℝ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        calc
          SpherePacking.Fischer.polynomialInner n
              (MvPolynomial.pderiv j
                (p : MvPolynomial (Fin n) ℝ))
              (MvPolynomial.pderiv j
                (q : MvPolynomial (Fin n) ℝ)) =
            SpherePacking.Fischer.polynomialInner n
              (MvPolynomial.pderiv j
                (q : MvPolynomial (Fin n) ℝ))
              (MvPolynomial.pderiv j
                (p : MvPolynomial (Fin n) ℝ)) :=
              SpherePacking.Fischer.polynomialInner_comm n _ _
          _ = SpherePacking.Fischer.polynomialInner n
              (MvPolynomial.X j *
                MvPolynomial.pderiv j
                  (q : MvPolynomial (Fin n) ℝ))
              (p : MvPolynomial (Fin n) ℝ) :=
              (SpherePacking.Fischer.polynomialInner_X_mul n j
                (MvPolynomial.pderiv j
                  (q : MvPolynomial (Fin n) ℝ))
                (p : MvPolynomial (Fin n) ℝ)).symm
          _ = SpherePacking.Fischer.polynomialInner n
              (p : MvPolynomial (Fin n) ℝ)
              (MvPolynomial.X j *
                MvPolynomial.pderiv j
                  (q : MvPolynomial (Fin n) ℝ)) :=
              SpherePacking.Fischer.polynomialInner_comm n _ _
    _ = SpherePacking.Fischer.polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (∑ j : Fin n,
          MvPolynomial.X j *
            MvPolynomial.pderiv j
              (q : MvPolynomial (Fin n) ℝ)) := by
          simpa using
            (SpherePacking.Fischer.polynomialInner_sum_right n
              (p : MvPolynomial (Fin n) ℝ) Finset.univ
              (fun j : Fin n =>
                MvPolynomial.X j *
                  MvPolynomial.pderiv j
                    (q : MvPolynomial (Fin n) ℝ))).symm
    _ = SpherePacking.Fischer.polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (((m + 1 : ℕ) : ℝ) •
          (q : MvPolynomial (Fin n) ℝ)) := by
          rw [SpherePacking.harmonicPolynomial_euler q,
            Nat.cast_smul_eq_nsmul]
    _ = ((m + 1 : ℕ) : ℝ) *
        SpherePacking.Fischer.polynomialInner n
          (p : MvPolynomial (Fin n) ℝ)
          (q : MvPolynomial (Fin n) ℝ) :=
      SpherePacking.Fischer.polynomialInner_smul_right n
        ((m + 1 : ℕ) : ℝ)
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ)
    _ = ((m + 1 : ℕ) : ℝ) * ⟪p, q⟫_ℝ := by
      rw [hpq]

def harmonicCoordinateRaising (n m : ℕ) (j : Fin n) :
    HarmonicSpace n m →ₗ[ℝ] HarmonicSpace n (m + 1) :=
  (harmonicCoordinateDerivative n m j).adjoint

def harmonicCoGradient (n m : ℕ) :
    HarmonicSpace n m →ₗ[ℝ]
      CoordinateHarmonicSpace n (m + 1) where
  toFun p :=
    WithLp.toLp 2 fun j : Fin n =>
      harmonicCoordinateRaising n m j p
  map_add' p q := by
    apply PiLp.ext
    intro j
    exact (harmonicCoordinateRaising n m j).map_add p q
  map_smul' c p := by
    apply PiLp.ext
    intro j
    exact (harmonicCoordinateRaising n m j).map_smul c p

theorem harmonicCoordinateRaising_eq_axisLift
    {n : ℕ} (hn : 0 < n) (k : ℕ) (j : Fin n) :
    harmonicCoordinateRaising n (k + 1) j =
      SpherePacking.harmonicAxisLift hn k (coordinateAxis n j) := by
  symm
  apply (LinearMap.eq_adjoint_iff
    (SpherePacking.harmonicAxisLift hn k (coordinateAxis n j))
    (harmonicCoordinateDerivative n (k + 1) j)).2
  intro p q
  calc
    ⟪SpherePacking.harmonicAxisLift hn k (coordinateAxis n j) p,
      q⟫_ℝ =
      SpherePacking.Fischer.harmonicInner n (k + 2)
        (SpherePacking.harmonicAxisLift hn k
          (coordinateAxis n j) p) q :=
      SpherePacking.Fischer.harmonic_inner_eq n (k + 2) _ _
    _ = SpherePacking.Fischer.harmonicInner n (k + 1) p
        (SpherePacking.harmonicDirectionalDerivative n
          (k + 1) (coordinateAxis n j) q) :=
      SpherePacking.harmonicAxisLift_fischer_adjoint
        hn k (coordinateAxis n j) p q
    _ = ⟪p, harmonicCoordinateDerivative n (k + 1) j q⟫_ℝ := by
      symm
      exact SpherePacking.Fischer.harmonic_inner_eq
        n (k + 1) p (harmonicCoordinateDerivative n (k + 1) j q)

theorem harmonicGradient_coGradient_orthogonal
    (n m : ℕ)
    (p : HarmonicSpace n (m + 2))
    (q : HarmonicSpace n m) :
    ⟪harmonicGradient n (m + 1) p,
      harmonicCoGradient n m q⟫_ℝ = 0 := by
  classical
  have hplap :
      SpherePacking.polynomialLaplacian n
        (p : MvPolynomial (Fin n) ℝ) = 0 := by
    have hp := (SpherePacking.mem_harmonicHomogeneousSubmodule
      (p : MvPolynomial (Fin n) ℝ)).mp p.property
    simpa only [SpherePacking.polynomialLaplacian_apply] using hp.2
  rw [PiLp.inner_apply]
  change
    (∑ j : Fin n,
      ⟪harmonicCoordinateDerivative n (m + 1) j p,
        (harmonicCoordinateDerivative n m j).adjoint q⟫_ℝ) = 0
  calc
    (∑ j : Fin n,
      ⟪harmonicCoordinateDerivative n (m + 1) j p,
        (harmonicCoordinateDerivative n m j).adjoint q⟫_ℝ) =
      ∑ j : Fin n,
        SpherePacking.Fischer.polynomialInner n
          (MvPolynomial.pderiv j
            (MvPolynomial.pderiv j
              (p : MvPolynomial (Fin n) ℝ)))
          (q : MvPolynomial (Fin n) ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          calc
            ⟪harmonicCoordinateDerivative n (m + 1) j p,
              (harmonicCoordinateDerivative n m j).adjoint q⟫_ℝ =
                ⟪harmonicCoordinateDerivative n m j
                    (harmonicCoordinateDerivative n (m + 1) j p),
                  q⟫_ℝ :=
              LinearMap.adjoint_inner_right
                (harmonicCoordinateDerivative n m j)
                (harmonicCoordinateDerivative n (m + 1) j p) q
            _ = SpherePacking.Fischer.polynomialInner n
                  (MvPolynomial.pderiv j
                    (MvPolynomial.pderiv j
                      (p : MvPolynomial (Fin n) ℝ)))
                  (q : MvPolynomial (Fin n) ℝ) := by
                rw [SpherePacking.Fischer.harmonic_inner_eq,
                  SpherePacking.Fischer.harmonicInner_eq_polynomialInner,
                  harmonicCoordinateDerivative_apply,
                  harmonicCoordinateDerivative_apply]
    _ = SpherePacking.Fischer.polynomialInner n
        (∑ j : Fin n,
          MvPolynomial.pderiv j
            (MvPolynomial.pderiv j
              (p : MvPolynomial (Fin n) ℝ)))
        (q : MvPolynomial (Fin n) ℝ) := by
          simpa using
            (SpherePacking.Fischer.polynomialInner_sum_left n
              Finset.univ
              (fun j : Fin n =>
                MvPolynomial.pderiv j
                  (MvPolynomial.pderiv j
                    (p : MvPolynomial (Fin n) ℝ)))
              (q : MvPolynomial (Fin n) ℝ)).symm
    _ = 0 := by
      rw [← SpherePacking.polynomialLaplacian_apply, hplap]
      rw [SpherePacking.Fischer.polynomialInner_comm]
      exact SpherePacking.fischer_polynomialInner_zero_right n
        (q : MvPolynomial (Fin n) ℝ)

def upperChannelDenominator (n m : ℕ) : ℝ :=
  2 * (m : ℝ) + (n : ℝ)

def upperChannelWeight (n m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) / upperChannelDenominator n m

theorem upperChannelDenominator_pos
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 < upperChannelDenominator n m := by
  unfold upperChannelDenominator
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  positivity

theorem upperChannelWeight_pos
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 < upperChannelWeight n m := by
  unfold upperChannelWeight
  apply div_pos
  · exact_mod_cast Nat.zero_lt_succ m
  · exact upperChannelDenominator_pos hn m

def upperChannelAdjoint (n m : ℕ) :
    HarmonicSpace n (m + 1) →ₗ[ℝ]
      CoordinateHarmonicSpace n m :=
  (Real.sqrt (upperChannelDenominator n m))⁻¹ •
    harmonicGradient n m

def upperChannel (n m : ℕ) :
    CoordinateHarmonicSpace n m →ₗ[ℝ]
      HarmonicSpace n (m + 1) :=
  (upperChannelAdjoint n m).adjoint

@[simp] theorem upperChannel_adjoint (n m : ℕ) :
    (upperChannel n m).adjoint = upperChannelAdjoint n m := by
  simp [upperChannel]

theorem upperChannelAdjoint_inner
    {n : ℕ} (hn : 0 < n) (m : ℕ)
    (p q : HarmonicSpace n (m + 1)) :
    ⟪upperChannelAdjoint n m p,
      upperChannelAdjoint n m q⟫_ℝ =
      upperChannelWeight n m * ⟪p, q⟫_ℝ := by
  have hden := upperChannelDenominator_pos hn m
  have hroot : Real.sqrt (upperChannelDenominator n m) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hden)
  change
    ⟪(Real.sqrt (upperChannelDenominator n m))⁻¹ •
        harmonicGradient n m p,
      (Real.sqrt (upperChannelDenominator n m))⁻¹ •
        harmonicGradient n m q⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right,
    harmonicGradient_inner]
  unfold upperChannelWeight
  calc
    (Real.sqrt (upperChannelDenominator n m))⁻¹ *
        ((Real.sqrt (upperChannelDenominator n m))⁻¹ *
          (((m + 1 : ℕ) : ℝ) * ⟪p, q⟫_ℝ)) =
      (((m + 1 : ℕ) : ℝ) /
        (Real.sqrt (upperChannelDenominator n m)) ^ 2) *
          ⟪p, q⟫_ℝ := by
          field_simp
    _ = (((m + 1 : ℕ) : ℝ) /
        upperChannelDenominator n m) * ⟪p, q⟫_ℝ := by
          rw [Real.sq_sqrt hden.le]

theorem adjoint_comp_self_of_inner
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (c : ℝ)
    (h : ∀ p q : E, ⟪A p, A q⟫_ℝ = c * ⟪p, q⟫_ℝ) :
    A.adjoint.comp A = c • LinearMap.id := by
  apply LinearMap.ext
  intro p
  apply ext_inner_left ℝ
  intro q
  change ⟪q, A.adjoint (A p)⟫_ℝ = ⟪q, c • p⟫_ℝ
  rw [LinearMap.adjoint_inner_right, h, real_inner_smul_right]

def normalizedChannelIsometry
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →ₗ[ℝ] F) (c : ℝ) (hc : 0 < c)
    (h : ∀ p q : E, ⟪A p, A q⟫_ℝ = c * ⟪p, q⟫_ℝ) :
    E →ₗᵢ[ℝ] F := by
  have hroot : Real.sqrt c ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hc)
  refine ((Real.sqrt c)⁻¹ • A).isometryOfInner ?_
  intro p q
  change
    ⟪(Real.sqrt c)⁻¹ • A p,
      (Real.sqrt c)⁻¹ • A q⟫_ℝ = ⟪p, q⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right, h]
  calc
    (Real.sqrt c)⁻¹ *
        ((Real.sqrt c)⁻¹ * (c * ⟪p, q⟫_ℝ)) =
      (c / (Real.sqrt c) ^ 2) * ⟪p, q⟫_ℝ := by
        field_simp
    _ = ⟪p, q⟫_ℝ := by
      rw [Real.sq_sqrt hc.le]
      simp [ne_of_gt hc]

def upperChannelIsometry
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    HarmonicSpace n (m + 1) →ₗᵢ[ℝ]
      CoordinateHarmonicSpace n m :=
  normalizedChannelIsometry
    (upperChannelAdjoint n m)
    (upperChannelWeight n m)
    (upperChannelWeight_pos hn m)
    (upperChannelAdjoint_inner hn m)

def lowerChannelWeight (n m : ℕ) : ℝ :=
  ((m : ℝ) + (n : ℝ) - 2) /
    (2 * (m : ℝ) + (n : ℝ) - 2)

theorem lowerChannelWeight_pos
    {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    0 < lowerChannelWeight n m := by
  unfold lowerChannelWeight
  have hnreal : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hmreal : 0 ≤ (m : ℝ) := by positivity
  apply div_pos <;> linarith

def lowerChannelAdjoint (n m : ℕ) :
    HarmonicSpace n m →ₗ[ℝ]
      CoordinateHarmonicSpace n (m + 1) :=
  (Real.sqrt (upperChannelDenominator n m))⁻¹ •
    harmonicCoGradient n m

def lowerChannel (n m : ℕ) :
    CoordinateHarmonicSpace n (m + 1) →ₗ[ℝ]
      HarmonicSpace n m :=
  (lowerChannelAdjoint n m).adjoint

@[simp] theorem lowerChannel_adjoint (n m : ℕ) :
    (lowerChannel n m).adjoint = lowerChannelAdjoint n m := by
  simp [lowerChannel]

theorem upperChannelAdjoint_lowerChannelAdjoint_orthogonal
    (n m : ℕ)
    (p : HarmonicSpace n (m + 2))
    (q : HarmonicSpace n m) :
    ⟪upperChannelAdjoint n (m + 1) p,
      lowerChannelAdjoint n m q⟫_ℝ = 0 := by
  change
    ⟪(Real.sqrt (upperChannelDenominator n (m + 1)))⁻¹ •
        harmonicGradient n (m + 1) p,
      (Real.sqrt (upperChannelDenominator n m))⁻¹ •
        harmonicCoGradient n m q⟫_ℝ = 0
  rw [real_inner_smul_left, real_inner_smul_right,
    harmonicGradient_coGradient_orthogonal]
  ring

theorem coordinatePolynomialMultiplication_derivative_sum
    (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (∑ j : Fin n,
      MvPolynomial.pderiv j (MvPolynomial.X j * p)) =
      (n : ℝ) • p +
        ∑ j : Fin n,
          MvPolynomial.X j * MvPolynomial.pderiv j p := by
  classical
  simp_rw [MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_self, one_mul]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_const, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

theorem radialGradient_derivative_sum
    (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (∑ j : Fin n,
      MvPolynomial.pderiv j
        (SpherePacking.radialPolynomial n *
          MvPolynomial.pderiv j p)) =
      (2 : MvPolynomial (Fin n) ℝ) *
          (∑ j : Fin n,
            MvPolynomial.X j * MvPolynomial.pderiv j p) +
        SpherePacking.radialPolynomial n *
          SpherePacking.polynomialLaplacian n p := by
  classical
  simp_rw [MvPolynomial.pderiv_mul,
    SpherePacking.pderiv_radialPolynomial]
  rw [Finset.sum_add_distrib,
    SpherePacking.polynomialLaplacian_apply,
    Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro j hj
    ring
  · rfl

theorem harmonicCoordinateMultiplication_derivative_sum
    (n m : ℕ) (p : HarmonicSpace n m) :
    (∑ j : Fin n,
      MvPolynomial.pderiv j
        (MvPolynomial.X j *
          (p : MvPolynomial (Fin n) ℝ))) =
      (((n + m : ℕ) : ℝ) •
        (p : MvPolynomial (Fin n) ℝ)) := by
  rw [coordinatePolynomialMultiplication_derivative_sum,
    SpherePacking.harmonicPolynomial_euler,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    add_nsmul]

def harmonicCoordinateRaisingZero
    (n : ℕ) (j : Fin n) :
    HarmonicSpace n 0 →ₗ[ℝ] HarmonicSpace n 1 := by
  refine (LinearMap.mulLeft ℝ
    (SpherePacking.axisPolynomial n (coordinateAxis n j))).restrict ?_
  intro p hp
  have hp' := (SpherePacking.mem_harmonicHomogeneousSubmodule p).mp hp
  have hplap : SpherePacking.polynomialLaplacian n p = 0 := by
    simpa only [SpherePacking.polynomialLaplacian_apply] using hp'.2
  have hderiv :
      SpherePacking.directionalDerivative n
        (coordinateAxis n j) p = 0 :=
    SpherePacking.directionalDerivative_eq_zero_of_isHomogeneous_zero
      (coordinateAxis n j) p hp'.1
  apply (SpherePacking.mem_harmonicHomogeneousSubmodule
    (SpherePacking.axisPolynomial n (coordinateAxis n j) * p)).mpr
  constructor
  · simpa using
      (SpherePacking.axisPolynomial_isHomogeneous
        (coordinateAxis n j)).mul hp'.1
  · rw [← SpherePacking.polynomialLaplacian_apply,
      SpherePacking.polynomialLaplacian_axis_mul_for_tangent,
      hderiv, hplap]
    simp

theorem harmonicCoordinateRaising_zero_eq
    (n : ℕ) (j : Fin n) :
    harmonicCoordinateRaising n 0 j =
      harmonicCoordinateRaisingZero n j := by
  symm
  apply (LinearMap.eq_adjoint_iff
    (harmonicCoordinateRaisingZero n j)
    (harmonicCoordinateDerivative n 0 j)).2
  intro p q
  calc
    ⟪harmonicCoordinateRaisingZero n j p, q⟫_ℝ =
      SpherePacking.Fischer.polynomialInner n
        (SpherePacking.axisPolynomial n (coordinateAxis n j) *
          (p : MvPolynomial (Fin n) ℝ))
        (q : MvPolynomial (Fin n) ℝ) := by
          rw [SpherePacking.Fischer.harmonic_inner_eq,
            SpherePacking.Fischer.harmonicInner_eq_polynomialInner]
          rfl
    _ = SpherePacking.Fischer.polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (SpherePacking.directionalDerivative n
          (coordinateAxis n j)
          (q : MvPolynomial (Fin n) ℝ)) :=
      SpherePacking.Fischer.polynomialInner_axis_directional n
        (coordinateAxis n j)
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ)
    _ = ⟪p, harmonicCoordinateDerivative n 0 j q⟫_ℝ := by
      symm
      rw [SpherePacking.Fischer.harmonic_inner_eq,
        SpherePacking.Fischer.harmonicInner_eq_polynomialInner]
      rfl

theorem harmonicCoordinateRaising_apply_polynomial
    {n : ℕ} (hn : 0 < n) (m : ℕ) (j : Fin n)
    (p : HarmonicSpace n m) :
    ((harmonicCoordinateRaising n m j p : HarmonicSpace n (m + 1)) :
        MvPolynomial (Fin n) ℝ) =
      MvPolynomial.X j * (p : MvPolynomial (Fin n) ℝ) -
        (upperChannelDenominator n (m - 1))⁻¹ •
          (SpherePacking.radialPolynomial n *
            MvPolynomial.pderiv j
              (p : MvPolynomial (Fin n) ℝ)) := by
  cases m with
  | zero =>
      have hp :=
        (SpherePacking.mem_harmonicHomogeneousSubmodule
          (p : MvPolynomial (Fin n) ℝ)).mp p.property
      have hd :
          MvPolynomial.pderiv j
            (p : MvPolynomial (Fin n) ℝ) = 0 := by
        have haxis :=
          SpherePacking.directionalDerivative_eq_zero_of_isHomogeneous_zero
            (coordinateAxis n j)
            (p : MvPolynomial (Fin n) ℝ) hp.1
        simpa only [directionalDerivative_coordinateAxis] using haxis
      rw [harmonicCoordinateRaising_zero_eq, hd]
      simp [harmonicCoordinateRaisingZero,
        axisPolynomial_coordinateAxis]
  | succ k =>
      rw [harmonicCoordinateRaising_eq_axisLift hn k j,
        SpherePacking.harmonicAxisLift_apply,
        SpherePacking.harmonicAxisProjectionOperator_apply,
        axisPolynomial_coordinateAxis,
        directionalDerivative_coordinateAxis]
      simp [upperChannelDenominator,
        SpherePacking.harmonicAxisProjectionDenominator]

def lowerFischerGradientWeight (n m : ℕ) : ℝ :=
  ((n + m : ℕ) : ℝ) -
    (upperChannelDenominator n (m - 1))⁻¹ * (2 * (m : ℝ))

theorem lowerFischerGradientWeight_eq
    {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    lowerFischerGradientWeight n m =
      upperChannelDenominator n m * lowerChannelWeight n m := by
  have hnreal : (3 : ℝ) ≤ n := by exact_mod_cast hn
  cases m with
  | zero =>
      have hnne : (n : ℝ) ≠ 0 := by positivity
      have hnsub : (n : ℝ) - 2 ≠ 0 := by linarith
      unfold lowerFischerGradientWeight upperChannelDenominator
        lowerChannelWeight
      norm_num
      field_simp
  | succ k =>
      have hkreal : 0 ≤ (k : ℝ) := by positivity
      have hden : 2 * (k : ℝ) + n ≠ 0 := by
        have : 0 < 2 * (k : ℝ) + n := by linarith
        exact ne_of_gt this
      have hden' : (n : ℝ) + (k : ℝ) * 2 ≠ 0 := by
        have : 0 < (n : ℝ) + (k : ℝ) * 2 := by nlinarith
        exact ne_of_gt this
      unfold lowerFischerGradientWeight upperChannelDenominator
        lowerChannelWeight
      push_cast
      ring_nf
      field_simp [hden, hden']
      ring

theorem harmonicCoordinateRaising_derivative_sum
    {n : ℕ} (hn : 3 ≤ n) (m : ℕ)
    (p : HarmonicSpace n m) :
    (∑ j : Fin n,
      MvPolynomial.pderiv j
        ((harmonicCoordinateRaising n m j p :
          HarmonicSpace n (m + 1)) : MvPolynomial (Fin n) ℝ)) =
      lowerFischerGradientWeight n m •
        (p : MvPolynomial (Fin n) ℝ) := by
  classical
  have hnpos : 0 < n := by omega
  have hp := (SpherePacking.mem_harmonicHomogeneousSubmodule
    (p : MvPolynomial (Fin n) ℝ)).mp p.property
  have hplap :
      SpherePacking.polynomialLaplacian n
        (p : MvPolynomial (Fin n) ℝ) = 0 := by
    simpa only [SpherePacking.polynomialLaplacian_apply] using hp.2
  have htwo : (2 : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.C (2 : ℝ) := by
    exact (map_ofNat
      (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ) 2).symm
  calc
    (∑ j : Fin n,
      MvPolynomial.pderiv j
        ((harmonicCoordinateRaising n m j p :
          HarmonicSpace n (m + 1)) : MvPolynomial (Fin n) ℝ)) =
      ∑ j : Fin n,
        MvPolynomial.pderiv j
          (MvPolynomial.X j * (p : MvPolynomial (Fin n) ℝ) -
            (upperChannelDenominator n (m - 1))⁻¹ •
              (SpherePacking.radialPolynomial n *
                MvPolynomial.pderiv j
                  (p : MvPolynomial (Fin n) ℝ))) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [harmonicCoordinateRaising_apply_polynomial hnpos m j p]
    _ =
      (∑ j : Fin n,
        MvPolynomial.pderiv j
          (MvPolynomial.X j * (p : MvPolynomial (Fin n) ℝ))) -
        (upperChannelDenominator n (m - 1))⁻¹ •
          (∑ j : Fin n,
            MvPolynomial.pderiv j
              (SpherePacking.radialPolynomial n *
                MvPolynomial.pderiv j
                  (p : MvPolynomial (Fin n) ℝ))) := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            rw [(MvPolynomial.pderiv j).map_sub,
              (MvPolynomial.pderiv j).map_smul]
    _ =
      (((n + m : ℕ) : ℝ) •
        (p : MvPolynomial (Fin n) ℝ)) -
        (upperChannelDenominator n (m - 1))⁻¹ •
          ((2 : MvPolynomial (Fin n) ℝ) *
            ((m : ℝ) • (p : MvPolynomial (Fin n) ℝ))) := by
            rw [harmonicCoordinateMultiplication_derivative_sum,
              radialGradient_derivative_sum,
              SpherePacking.harmonicPolynomial_euler, hplap]
            simp only [mul_zero, add_zero]
            rw [Nat.cast_smul_eq_nsmul ℝ m
              (p : MvPolynomial (Fin n) ℝ)]
    _ = lowerFischerGradientWeight n m •
        (p : MvPolynomial (Fin n) ℝ) := by
          rw [htwo, MvPolynomial.C_mul',
            smul_smul, smul_smul, ← sub_smul]
          unfold lowerFischerGradientWeight
          congr 1
          ring

theorem harmonicCoGradient_inner
    {n : ℕ} (hn : 3 ≤ n) (m : ℕ)
    (p q : HarmonicSpace n m) :
    ⟪harmonicCoGradient n m p,
      harmonicCoGradient n m q⟫_ℝ =
      (upperChannelDenominator n m * lowerChannelWeight n m) *
        ⟪p, q⟫_ℝ := by
  classical
  rw [PiLp.inner_apply]
  change
    (∑ j : Fin n,
      ⟪harmonicCoordinateRaising n m j p,
        harmonicCoordinateRaising n m j q⟫_ℝ) =
      (upperChannelDenominator n m * lowerChannelWeight n m) *
        ⟪p, q⟫_ℝ
  calc
    (∑ j : Fin n,
      ⟪harmonicCoordinateRaising n m j p,
        harmonicCoordinateRaising n m j q⟫_ℝ) =
      ∑ j : Fin n,
        SpherePacking.Fischer.polynomialInner n
          (p : MvPolynomial (Fin n) ℝ)
          (MvPolynomial.pderiv j
            ((harmonicCoordinateRaising n m j q :
              HarmonicSpace n (m + 1)) :
                MvPolynomial (Fin n) ℝ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        calc
          ⟪harmonicCoordinateRaising n m j p,
            harmonicCoordinateRaising n m j q⟫_ℝ =
            ⟪p,
              harmonicCoordinateDerivative n m j
                (harmonicCoordinateRaising n m j q)⟫_ℝ :=
              LinearMap.adjoint_inner_left
                (harmonicCoordinateDerivative n m j)
                (harmonicCoordinateRaising n m j q) p
          _ = SpherePacking.Fischer.polynomialInner n
              (p : MvPolynomial (Fin n) ℝ)
              (MvPolynomial.pderiv j
                ((harmonicCoordinateRaising n m j q :
                  HarmonicSpace n (m + 1)) :
                    MvPolynomial (Fin n) ℝ)) := by
                rw [SpherePacking.Fischer.harmonic_inner_eq,
                  SpherePacking.Fischer.harmonicInner_eq_polynomialInner,
                  harmonicCoordinateDerivative_apply]
    _ = SpherePacking.Fischer.polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (∑ j : Fin n,
          MvPolynomial.pderiv j
            ((harmonicCoordinateRaising n m j q :
              HarmonicSpace n (m + 1)) :
                MvPolynomial (Fin n) ℝ)) := by
          simpa using
            (SpherePacking.Fischer.polynomialInner_sum_right n
              (p : MvPolynomial (Fin n) ℝ) Finset.univ
              (fun j : Fin n =>
                MvPolynomial.pderiv j
                  ((harmonicCoordinateRaising n m j q :
                    HarmonicSpace n (m + 1)) :
                      MvPolynomial (Fin n) ℝ))).symm
    _ = lowerFischerGradientWeight n m *
        SpherePacking.Fischer.polynomialInner n
          (p : MvPolynomial (Fin n) ℝ)
          (q : MvPolynomial (Fin n) ℝ) := by
          rw [harmonicCoordinateRaising_derivative_sum hn m q,
            SpherePacking.Fischer.polynomialInner_smul_right]
    _ = (upperChannelDenominator n m * lowerChannelWeight n m) *
        ⟪p, q⟫_ℝ := by
          rw [lowerFischerGradientWeight_eq hn m,
            SpherePacking.Fischer.harmonic_inner_eq,
            SpherePacking.Fischer.harmonicInner_eq_polynomialInner]

theorem lowerChannelAdjoint_inner
    {n : ℕ} (hn : 3 ≤ n) (m : ℕ)
    (p q : HarmonicSpace n m) :
    ⟪lowerChannelAdjoint n m p,
      lowerChannelAdjoint n m q⟫_ℝ =
      lowerChannelWeight n m * ⟪p, q⟫_ℝ := by
  have hden := upperChannelDenominator_pos
    (show 0 < n by omega) m
  have hroot : Real.sqrt (upperChannelDenominator n m) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hden)
  change
    ⟪(Real.sqrt (upperChannelDenominator n m))⁻¹ •
        harmonicCoGradient n m p,
      (Real.sqrt (upperChannelDenominator n m))⁻¹ •
        harmonicCoGradient n m q⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right,
    harmonicCoGradient_inner hn m]
  calc
    (Real.sqrt (upperChannelDenominator n m))⁻¹ *
      ((Real.sqrt (upperChannelDenominator n m))⁻¹ *
        ((upperChannelDenominator n m * lowerChannelWeight n m) *
          ⟪p, q⟫_ℝ)) =
      ((upperChannelDenominator n m * lowerChannelWeight n m) /
        (Real.sqrt (upperChannelDenominator n m)) ^ 2) *
          ⟪p, q⟫_ℝ := by
            field_simp
    _ = lowerChannelWeight n m * ⟪p, q⟫_ℝ := by
          rw [Real.sq_sqrt hden.le]
          field_simp

def lowerChannelIsometry
    {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    HarmonicSpace n m →ₗᵢ[ℝ]
      CoordinateHarmonicSpace n (m + 1) :=
  normalizedChannelIsometry
    (lowerChannelAdjoint n m)
    (lowerChannelWeight n m)
    (lowerChannelWeight_pos hn m)
    (lowerChannelAdjoint_inner hn m)

theorem upperChannelIsometry_lowerChannelIsometry_orthogonal
    {n : ℕ} (hn : 3 ≤ n) (m : ℕ)
    (p : HarmonicSpace n (m + 2))
    (q : HarmonicSpace n m) :
    ⟪upperChannelIsometry (show 0 < n by omega) (m + 1) p,
      lowerChannelIsometry hn m q⟫_ℝ = 0 := by
  change
    ⟪(Real.sqrt (upperChannelWeight n (m + 1)))⁻¹ •
        upperChannelAdjoint n (m + 1) p,
      (Real.sqrt (lowerChannelWeight n m))⁻¹ •
        lowerChannelAdjoint n m q⟫_ℝ = 0
  rw [real_inner_smul_left, real_inner_smul_right,
    upperChannelAdjoint_lowerChannelAdjoint_orthogonal]
  ring

end HarmonicCoordinateOperators

end

end SpherePacking
