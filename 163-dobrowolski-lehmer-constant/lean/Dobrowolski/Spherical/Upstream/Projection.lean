import Dobrowolski.Spherical.Upstream.Operators

/-!
Finite spherical-code estimates adapted from OpenAI's ten-proofs, MetricCodes.lean.
Revision 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6. Distributed under the Apache
License, Version 2.0. See the accompanying LICENSE file.
-/

namespace SpherePacking

noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
namespace HarmonicSourceProjection

open SpherePacking.HarmonicCoordinateOperators

def harmonicAxisTensor (n m : ℕ) (x : SpherePacking.Euclidean n) :
    HarmonicSpace n m →ₗ[ℝ] CoordinateHarmonicSpace n m where
  toFun p := WithLp.toLp 2 fun j : Fin n => x j • p
  map_add' p q := by
    apply PiLp.ext
    intro j
    exact smul_add (x j) p q
  map_smul' c p := by
    apply PiLp.ext
    intro j
    exact smul_comm (x j) c p

def solidHarmonicSource
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ)
    (x : SpherePacking.Euclidean n) (hx : ‖x‖ = 1) :
    SpherePacking.tangentHarmonicSubmodule n k x →ₗ[ℝ]
      CoordinateHarmonicSpace n (k + r) :=
  (harmonicAxisTensor n (k + r) x).comp
    (SpherePacking.solidHarmonicAxisPolynomialIsometry
      hn k r x hx).toLinearMap

theorem upperChannel_harmonicAxisTensor_inner
    (n m : ℕ) (x : SpherePacking.Euclidean n)
    (p : HarmonicSpace n m)
    (q : HarmonicSpace n (m + 1)) :
    ⟪upperChannel n m (harmonicAxisTensor n m x p), q⟫_ℝ =
      (Real.sqrt (upperChannelDenominator n m))⁻¹ *
        SpherePacking.Fischer.polynomialInner n
          (SpherePacking.axisPolynomial n x *
            (p : MvPolynomial (Fin n) ℝ))
          (q : MvPolynomial (Fin n) ℝ) := by
  classical
  have hsingle (j : Fin n) :
      ⟪x j • p,
        (Real.sqrt (upperChannelDenominator n m))⁻¹ •
          harmonicCoordinateDerivative n m j q⟫_ℝ =
        (Real.sqrt (upperChannelDenominator n m))⁻¹ *
          SpherePacking.Fischer.polynomialInner n
            (p : MvPolynomial (Fin n) ℝ)
            (x j • MvPolynomial.pderiv j
              (q : MvPolynomial (Fin n) ℝ)) := by
    rw [SpherePacking.Fischer.harmonic_inner_eq,
      SpherePacking.Fischer.harmonicInner_eq_polynomialInner]
    change
      SpherePacking.Fischer.polynomialInner n
          (x j • (p : MvPolynomial (Fin n) ℝ))
          ((Real.sqrt (upperChannelDenominator n m))⁻¹ •
            ((harmonicCoordinateDerivative n m j q :
              HarmonicSpace n m) : MvPolynomial (Fin n) ℝ)) =
        (Real.sqrt (upperChannelDenominator n m))⁻¹ *
          SpherePacking.Fischer.polynomialInner n
            (p : MvPolynomial (Fin n) ℝ)
            (x j • MvPolynomial.pderiv j
              (q : MvPolynomial (Fin n) ℝ))
    rw [harmonicCoordinateDerivative_apply,
      SpherePacking.Fischer.polynomialInner_smul_left,
      SpherePacking.Fischer.polynomialInner_smul_right,
      SpherePacking.Fischer.polynomialInner_smul_right]
    ring
  calc
    ⟪upperChannel n m (harmonicAxisTensor n m x p), q⟫_ℝ =
      ⟪harmonicAxisTensor n m x p,
        upperChannelAdjoint n m q⟫_ℝ := by
        rw [← upperChannel_adjoint]
        exact
          (LinearMap.adjoint_inner_right (upperChannel n m)
            (harmonicAxisTensor n m x p) q).symm
    _ =
      ∑ j : Fin n,
        ⟪x j • p,
          (Real.sqrt (upperChannelDenominator n m))⁻¹ •
            harmonicCoordinateDerivative n m j q⟫_ℝ := by
        rw [PiLp.inner_apply]
        rfl
    _ =
      ∑ j : Fin n,
        (Real.sqrt (upperChannelDenominator n m))⁻¹ *
          SpherePacking.Fischer.polynomialInner n
            (p : MvPolynomial (Fin n) ℝ)
            (x j • MvPolynomial.pderiv j
              (q : MvPolynomial (Fin n) ℝ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hsingle j
    _ =
      (Real.sqrt (upperChannelDenominator n m))⁻¹ *
        SpherePacking.Fischer.polynomialInner n
          (p : MvPolynomial (Fin n) ℝ)
          (SpherePacking.directionalDerivative n x
            (q : MvPolynomial (Fin n) ℝ)) := by
        rw [SpherePacking.directionalDerivative_apply,
          SpherePacking.Fischer.polynomialInner_sum_right,
          Finset.mul_sum]
    _ = _ := by
        rw [SpherePacking.Fischer.polynomialInner_axis_directional]

theorem solidHarmonicAxisLift_axis_pairing
    {n k : ℕ} (x : SpherePacking.Euclidean n)
    (p : SpherePacking.tangentHarmonicSubmodule n k x)
    (r : ℕ)
    (q : SpherePacking.harmonicHomogeneousSubmodule
      n ((k + r) + 1)) :
    (2 * (r : ℝ) + SpherePacking.harmonicAxisParameter n k - 2) *
      SpherePacking.Fischer.polynomialInner n
        (SpherePacking.axisPolynomial n x *
          SpherePacking.solidHarmonicAxisLift n k x r
            (p : MvPolynomial (Fin n) ℝ))
        (q : MvPolynomial (Fin n) ℝ) =
      SpherePacking.Fischer.polynomialInner n
        (SpherePacking.solidHarmonicAxisLift n k x (r + 1)
          (p : MvPolynomial (Fin n) ℝ))
        (q : MvPolynomial (Fin n) ℝ) := by
  have hrad :=
    SpherePacking.fischer_polynomialInner_radial_harmonic
      (SpherePacking.solidHarmonicAxisLift n k x (r - 1)
        (p : MvPolynomial (Fin n) ℝ)) q
  rw [SpherePacking.solidHarmonicAxisLift_succ_apply,
    SpherePacking.fischer_polynomialInner_sub_left,
    mul_assoc,
    SpherePacking.fischer_polynomialInner_constant_mul_left,
    mul_assoc,
    SpherePacking.fischer_polynomialInner_constant_mul_left,
    hrad, mul_zero, sub_zero]

def solidHarmonicSourceUpperCoefficient (n k r : ℕ) : ℝ :=
  Real.sqrt (SpherePacking.solidHarmonicAxisFischerScale
      n k (r + 1)) /
    ((2 * (r : ℝ) + SpherePacking.harmonicAxisParameter n k - 2) *
      Real.sqrt (SpherePacking.solidHarmonicAxisFischerScale n k r) *
      Real.sqrt (upperChannelDenominator n (k + r)))

theorem upperChannel_solidHarmonicSource
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ)
    (x : SpherePacking.Euclidean n) (hx : ‖x‖ = 1)
    (p : SpherePacking.tangentHarmonicSubmodule n k x) :
    upperChannel n (k + r)
        (solidHarmonicSource hn k r x hx p) =
      solidHarmonicSourceUpperCoefficient n k r •
        SpherePacking.solidHarmonicAxisPolynomialIsometry
          hn k (r + 1) x hx p := by
  have hnreal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkreal : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hrreal : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hraise :
      0 < 2 * (r : ℝ) +
        SpherePacking.harmonicAxisParameter n k - 2 := by
    unfold SpherePacking.harmonicAxisParameter
    linarith
  have hscale :=
    SpherePacking.solidHarmonicAxisFischerScale_pos hn k r
  have hscale_next :=
    SpherePacking.solidHarmonicAxisFischerScale_pos hn k (r + 1)
  have hden := upperChannelDenominator_pos (by omega : 0 < n) (k + r)
  have hsqrt :
      Real.sqrt
        (SpherePacking.solidHarmonicAxisFischerScale n k r) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hscale)
  have hsqrt_next :
      Real.sqrt
        (SpherePacking.solidHarmonicAxisFischerScale
          n k (r + 1)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hscale_next)
  have hsqrt_den :
      Real.sqrt (upperChannelDenominator n (k + r)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hden)
  apply ext_inner_right ℝ
  intro q
  change
    ⟪upperChannel n (k + r)
        (harmonicAxisTensor n (k + r) x
          (SpherePacking.solidHarmonicAxisPolynomialIsometry
            hn k r x hx p)), q⟫_ℝ =
      ⟪solidHarmonicSourceUpperCoefficient n k r •
          SpherePacking.solidHarmonicAxisPolynomialIsometry
            hn k (r + 1) x hx p, q⟫_ℝ
  rw [upperChannel_harmonicAxisTensor_inner,
    SpherePacking.Fischer.harmonic_inner_eq,
    SpherePacking.Fischer.harmonicInner_eq_polynomialInner]
  change
    (Real.sqrt (upperChannelDenominator n (k + r)))⁻¹ *
      SpherePacking.Fischer.polynomialInner n
        (SpherePacking.axisPolynomial n x *
          ((Real.sqrt
              (SpherePacking.solidHarmonicAxisFischerScale n k r))⁻¹ •
            SpherePacking.solidHarmonicAxisLift n k x r
              (p : MvPolynomial (Fin n) ℝ)))
        (q : MvPolynomial (Fin n) ℝ) =
      SpherePacking.Fischer.polynomialInner n
        (solidHarmonicSourceUpperCoefficient n k r •
          ((Real.sqrt
              (SpherePacking.solidHarmonicAxisFischerScale
                n k (r + 1)))⁻¹ •
            SpherePacking.solidHarmonicAxisLift n k x (r + 1)
              (p : MvPolynomial (Fin n) ℝ)))
        (q : MvPolynomial (Fin n) ℝ)
  rw [mul_smul_comm,
    SpherePacking.Fischer.polynomialInner_smul_left,
    SpherePacking.Fischer.polynomialInner_smul_left,
    SpherePacking.Fischer.polynomialInner_smul_left]
  unfold solidHarmonicSourceUpperCoefficient
  field_simp [hsqrt, hsqrt_next, hsqrt_den, ne_of_gt hraise]
  simpa only [mul_comm] using
    solidHarmonicAxisLift_axis_pairing x p r q

theorem solidHarmonicSourceUpperCoefficient_pos
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ) :
    0 < solidHarmonicSourceUpperCoefficient n k r := by
  have hnreal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkreal : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hrreal : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hraise :
      0 < 2 * (r : ℝ) +
        SpherePacking.harmonicAxisParameter n k - 2 := by
    unfold SpherePacking.harmonicAxisParameter
    linarith
  unfold solidHarmonicSourceUpperCoefficient
  apply div_pos
  · exact Real.sqrt_pos.mpr
      (SpherePacking.solidHarmonicAxisFischerScale_pos
        hn k (r + 1))
  · exact mul_pos
      (mul_pos hraise (Real.sqrt_pos.mpr
        (SpherePacking.solidHarmonicAxisFischerScale_pos hn k r)))
      (Real.sqrt_pos.mpr
        (upperChannelDenominator_pos (by omega : 0 < n) (k + r)))

def solidHarmonicSourceUpperIsometryCoefficient
    (n k r : ℕ) : ℝ :=
  solidHarmonicSourceUpperCoefficient n k r /
    Real.sqrt (upperChannelWeight n (k + r))

theorem solidHarmonicSourceUpperCoefficient_sq
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ) :
    solidHarmonicSourceUpperCoefficient n k r ^ 2 =
      (((r : ℝ) + 1) *
        ((r : ℝ) + SpherePacking.harmonicAxisParameter n k - 2)) /
        ((2 * (r : ℝ) +
          SpherePacking.harmonicAxisParameter n k - 2) *
          upperChannelDenominator n (k + r)) := by
  have hnreal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkreal : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hrreal : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hraise :
      0 < 2 * (r : ℝ) +
        SpherePacking.harmonicAxisParameter n k - 2 := by
    unfold SpherePacking.harmonicAxisParameter
    linarith
  have hscale :=
    SpherePacking.solidHarmonicAxisFischerScale_pos hn k r
  have hscale_next :=
    SpherePacking.solidHarmonicAxisFischerScale_pos hn k (r + 1)
  have hden :=
    upperChannelDenominator_pos (by omega : 0 < n) (k + r)
  unfold solidHarmonicSourceUpperCoefficient
  rw [div_pow, mul_pow, mul_pow,
    Real.sq_sqrt hscale_next.le,
    Real.sq_sqrt hscale.le,
    Real.sq_sqrt hden.le,
    SpherePacking.solidHarmonicAxisFischerScale_succ]
  field_simp [ne_of_gt hraise, ne_of_gt hscale,
    ne_of_gt hden]

theorem solidHarmonicSourceUpperIsometryCoefficient_sq
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ) :
    solidHarmonicSourceUpperIsometryCoefficient n k r ^ 2 =
      SpherePacking.Gegenbauer.alphaSq n k (k + r) := by
  have hnreal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkreal : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hrreal : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hraise :
      0 < 2 * (r : ℝ) +
        SpherePacking.harmonicAxisParameter n k - 2 := by
    unfold SpherePacking.harmonicAxisParameter
    linarith
  have hden :=
    upperChannelDenominator_pos (by omega : 0 < n) (k + r)
  have hweight :=
    upperChannelWeight_pos (by omega : 0 < n) (k + r)
  unfold solidHarmonicSourceUpperIsometryCoefficient
  rw [div_pow, Real.sq_sqrt hweight.le,
    solidHarmonicSourceUpperCoefficient_sq hn k r]
  unfold upperChannelWeight upperChannelDenominator
    SpherePacking.Gegenbauer.alphaSq
    SpherePacking.harmonicAxisParameter
  push_cast
  field_simp
  ring

theorem solidHarmonicSourceUpperIsometryCoefficient_pos
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ) :
    0 < solidHarmonicSourceUpperIsometryCoefficient n k r := by
  unfold solidHarmonicSourceUpperIsometryCoefficient
  exact div_pos
    (solidHarmonicSourceUpperCoefficient_pos hn k r)
    (Real.sqrt_pos.mpr
      (upperChannelWeight_pos (by omega : 0 < n) (k + r)))

theorem solidHarmonicSourceUpperIsometryCoefficient_eq_sqrt
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ) :
    solidHarmonicSourceUpperIsometryCoefficient n k r =
      Real.sqrt (SpherePacking.Gegenbauer.alphaSq n k (k + r)) := by
  have hcoef := solidHarmonicSourceUpperIsometryCoefficient_pos hn k r
  have halpha := SpherePacking.Gegenbauer.alphaSq_pos hn
    (show k ≤ k + r by omega)
  have hsquare := solidHarmonicSourceUpperIsometryCoefficient_sq
    hn k r
  have hroot := Real.sq_sqrt halpha.le
  have hroot_nonneg :=
    Real.sqrt_nonneg (SpherePacking.Gegenbauer.alphaSq n k (k + r))
  nlinarith

theorem harmonic_inner_smul_right
    (n m : ℕ) (p q : HarmonicSpace n m) (c : ℝ) :
    ⟪p, c • q⟫_ℝ = c * ⟪p, q⟫_ℝ := by
  rw [SpherePacking.Fischer.harmonic_inner_eq,
    SpherePacking.Fischer.harmonicInner_eq_polynomialInner,
    SpherePacking.Fischer.harmonic_inner_eq,
    SpherePacking.Fischer.harmonicInner_eq_polynomialInner]
  change
    SpherePacking.Fischer.polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (c • (q : MvPolynomial (Fin n) ℝ)) =
      c * SpherePacking.Fischer.polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ)
  exact SpherePacking.Fischer.polynomialInner_smul_right n c
    (p : MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ)

theorem harmonic_inner_smul_left
    (n m : ℕ) (p q : HarmonicSpace n m) (c : ℝ) :
    ⟪c • p, q⟫_ℝ = c * ⟪p, q⟫_ℝ := by
  rw [SpherePacking.Fischer.harmonic_inner_eq,
    SpherePacking.Fischer.harmonicInner_eq_polynomialInner,
    SpherePacking.Fischer.harmonic_inner_eq,
    SpherePacking.Fischer.harmonicInner_eq_polynomialInner]
  change
    SpherePacking.Fischer.polynomialInner n
        (c • (p : MvPolynomial (Fin n) ℝ))
        (q : MvPolynomial (Fin n) ℝ) =
      c * SpherePacking.Fischer.polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ)
  exact SpherePacking.Fischer.polynomialInner_smul_left n c
    (p : MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ)

theorem upperChannelIsometry_adjoint_solidHarmonicSource
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ)
    (x : SpherePacking.Euclidean n) (hx : ‖x‖ = 1)
    (p : SpherePacking.tangentHarmonicSubmodule n k x) :
    (upperChannelIsometry (by omega : 0 < n)
      (k + r)).toLinearMap.adjoint
        (solidHarmonicSource hn k r x hx p) =
      Real.sqrt
          (SpherePacking.Gegenbauer.alphaSq n k (k + r)) •
        SpherePacking.solidHarmonicAxisPolynomialIsometry
          hn k (r + 1) x hx p := by
  apply ext_inner_left ℝ
  intro q
  calc
    ⟪q,
      (upperChannelIsometry (by omega : 0 < n)
        (k + r)).toLinearMap.adjoint
          (solidHarmonicSource hn k r x hx p)⟫_ℝ =
      ⟪upperChannelIsometry (by omega : 0 < n)
          (k + r) q,
        solidHarmonicSource hn k r x hx p⟫_ℝ :=
        LinearMap.adjoint_inner_right
          (upperChannelIsometry (by omega : 0 < n)
            (k + r)).toLinearMap q
          (solidHarmonicSource hn k r x hx p)
    _ =
      ⟪(Real.sqrt (upperChannelWeight n (k + r)))⁻¹ •
          upperChannelAdjoint n (k + r) q,
        solidHarmonicSource hn k r x hx p⟫_ℝ := by
        rfl
    _ =
      (Real.sqrt (upperChannelWeight n (k + r)))⁻¹ *
        ⟪upperChannelAdjoint n (k + r) q,
          solidHarmonicSource hn k r x hx p⟫_ℝ := by
        rw [real_inner_smul_left]
    _ =
      (Real.sqrt (upperChannelWeight n (k + r)))⁻¹ *
        ⟪q, upperChannel n (k + r)
          (solidHarmonicSource hn k r x hx p)⟫_ℝ := by
        have hadjoint :=
          LinearMap.adjoint_inner_left (upperChannel n (k + r))
            (solidHarmonicSource hn k r x hx p) q
        rw [upperChannel_adjoint] at hadjoint
        exact congrArg
          (fun z : ℝ =>
            (Real.sqrt (upperChannelWeight n (k + r)))⁻¹ * z)
          hadjoint
    _ =
      (Real.sqrt (upperChannelWeight n (k + r)))⁻¹ *
        ⟪q,
          solidHarmonicSourceUpperCoefficient n k r •
            SpherePacking.solidHarmonicAxisPolynomialIsometry
              hn k (r + 1) x hx p⟫_ℝ := by
        rw [upperChannel_solidHarmonicSource hn k r x hx p]
    _ =
      solidHarmonicSourceUpperIsometryCoefficient n k r *
        ⟪q,
          SpherePacking.solidHarmonicAxisPolynomialIsometry
            hn k (r + 1) x hx p⟫_ℝ := by
        rw [harmonic_inner_smul_right]
        unfold solidHarmonicSourceUpperIsometryCoefficient
        ring
    _ =
      ⟪q,
        Real.sqrt (SpherePacking.Gegenbauer.alphaSq n k (k + r)) •
          SpherePacking.solidHarmonicAxisPolynomialIsometry
            hn k (r + 1) x hx p⟫_ℝ := by
        rw [harmonic_inner_smul_right,
          solidHarmonicSourceUpperIsometryCoefficient_eq_sqrt
            hn k r]

theorem lowerChannel_harmonicAxisTensor_inner
    (n m : ℕ) (x : SpherePacking.Euclidean n)
    (p : HarmonicSpace n (m + 1))
    (q : HarmonicSpace n m) :
    ⟪lowerChannel n m (harmonicAxisTensor n (m + 1) x p), q⟫_ℝ =
      (Real.sqrt (upperChannelDenominator n m))⁻¹ *
        SpherePacking.Fischer.polynomialInner n
          (SpherePacking.directionalDerivative n x
            (p : MvPolynomial (Fin n) ℝ))
          (q : MvPolynomial (Fin n) ℝ) := by
  classical
  have hsingle (j : Fin n) :
      ⟪x j • p,
        (Real.sqrt (upperChannelDenominator n m))⁻¹ •
          harmonicCoordinateRaising n m j q⟫_ℝ =
        (Real.sqrt (upperChannelDenominator n m))⁻¹ *
          SpherePacking.Fischer.polynomialInner n
            (x j • MvPolynomial.pderiv j
              (p : MvPolynomial (Fin n) ℝ))
            (q : MvPolynomial (Fin n) ℝ) := by
    rw [harmonic_inner_smul_left,
      harmonic_inner_smul_right]
    have hadjoint :=
      LinearMap.adjoint_inner_right
        (harmonicCoordinateDerivative n m j) p q
    change
      ⟪p, harmonicCoordinateRaising n m j q⟫_ℝ =
        ⟪harmonicCoordinateDerivative n m j p, q⟫_ℝ
      at hadjoint
    rw [hadjoint,
      SpherePacking.Fischer.harmonic_inner_eq,
      SpherePacking.Fischer.harmonicInner_eq_polynomialInner,
      harmonicCoordinateDerivative_apply,
      SpherePacking.Fischer.polynomialInner_smul_left]
    ring
  calc
    ⟪lowerChannel n m (harmonicAxisTensor n (m + 1) x p), q⟫_ℝ =
      ⟪harmonicAxisTensor n (m + 1) x p,
        lowerChannelAdjoint n m q⟫_ℝ := by
        rw [← lowerChannel_adjoint]
        exact
          (LinearMap.adjoint_inner_right (lowerChannel n m)
            (harmonicAxisTensor n (m + 1) x p) q).symm
    _ =
      ∑ j : Fin n,
        ⟪x j • p,
          (Real.sqrt (upperChannelDenominator n m))⁻¹ •
            harmonicCoordinateRaising n m j q⟫_ℝ := by
        rw [PiLp.inner_apply]
        rfl
    _ =
      ∑ j : Fin n,
        (Real.sqrt (upperChannelDenominator n m))⁻¹ *
          SpherePacking.Fischer.polynomialInner n
            (x j • MvPolynomial.pderiv j
              (p : MvPolynomial (Fin n) ℝ))
            (q : MvPolynomial (Fin n) ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hsingle j
    _ = _ := by
        rw [SpherePacking.directionalDerivative_apply,
          SpherePacking.Fischer.polynomialInner_sum_left,
          Finset.mul_sum]

def solidHarmonicSourceLowerCoefficient (n k r : ℕ) : ℝ :=
  (((r : ℝ) + 1) *
    ((r : ℝ) + SpherePacking.harmonicAxisParameter n k - 2) *
    Real.sqrt (SpherePacking.solidHarmonicAxisFischerScale n k r)) /
      (Real.sqrt
        (SpherePacking.solidHarmonicAxisFischerScale n k (r + 1)) *
        Real.sqrt (upperChannelDenominator n (k + r)))

theorem lowerChannel_solidHarmonicSource
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ)
    (x : SpherePacking.Euclidean n) (hx : ‖x‖ = 1)
    (p : SpherePacking.tangentHarmonicSubmodule n k x) :
    lowerChannel n (k + r)
        (solidHarmonicSource hn k (r + 1) x hx p) =
      solidHarmonicSourceLowerCoefficient n k r •
        SpherePacking.solidHarmonicAxisPolynomialIsometry
          hn k r x hx p := by
  have hscale :=
    SpherePacking.solidHarmonicAxisFischerScale_pos hn k r
  have hscale_next :=
    SpherePacking.solidHarmonicAxisFischerScale_pos hn k (r + 1)
  have hden :=
    upperChannelDenominator_pos (by omega : 0 < n) (k + r)
  have hsqrt :
      Real.sqrt
        (SpherePacking.solidHarmonicAxisFischerScale n k r) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hscale)
  have hsqrt_next :
      Real.sqrt
        (SpherePacking.solidHarmonicAxisFischerScale
          n k (r + 1)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hscale_next)
  have hsqrt_den :
      Real.sqrt (upperChannelDenominator n (k + r)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hden)
  apply ext_inner_right ℝ
  intro q
  change
    ⟪lowerChannel n (k + r)
        (harmonicAxisTensor n ((k + r) + 1) x
          (SpherePacking.solidHarmonicAxisPolynomialIsometry
            hn k (r + 1) x hx p)), q⟫_ℝ =
      ⟪solidHarmonicSourceLowerCoefficient n k r •
          SpherePacking.solidHarmonicAxisPolynomialIsometry
            hn k r x hx p, q⟫_ℝ
  rw [lowerChannel_harmonicAxisTensor_inner,
    SpherePacking.Fischer.harmonic_inner_eq,
    SpherePacking.Fischer.harmonicInner_eq_polynomialInner]
  change
    (Real.sqrt (upperChannelDenominator n (k + r)))⁻¹ *
      SpherePacking.Fischer.polynomialInner n
        (SpherePacking.directionalDerivative n x
          ((Real.sqrt
              (SpherePacking.solidHarmonicAxisFischerScale
                n k (r + 1)))⁻¹ •
            SpherePacking.solidHarmonicAxisLift n k x (r + 1)
              (p : MvPolynomial (Fin n) ℝ)))
        (q : MvPolynomial (Fin n) ℝ) =
      SpherePacking.Fischer.polynomialInner n
        (solidHarmonicSourceLowerCoefficient n k r •
          ((Real.sqrt
              (SpherePacking.solidHarmonicAxisFischerScale n k r))⁻¹ •
            SpherePacking.solidHarmonicAxisLift n k x r
              (p : MvPolynomial (Fin n) ℝ)))
        (q : MvPolynomial (Fin n) ℝ)
  rw [map_smul,
    SpherePacking.Fischer.polynomialInner_smul_left,
    SpherePacking.Fischer.polynomialInner_smul_left,
    SpherePacking.Fischer.polynomialInner_smul_left]
  have hder :=
    (SpherePacking.solidHarmonicAxisLift_harmonic_and_directional
      x hx p.property (r + 1)).2
  simp only [Nat.add_sub_cancel] at hder
  rw [hder,
    SpherePacking.fischer_polynomialInner_constant_mul_left]
  unfold solidHarmonicSourceLowerCoefficient
  push_cast
  field_simp [hsqrt, hsqrt_next, hsqrt_den]
  ring

def solidHarmonicSourceLowerIsometryCoefficient
    (n k r : ℕ) : ℝ :=
  solidHarmonicSourceLowerCoefficient n k r /
    Real.sqrt (lowerChannelWeight n (k + r))

theorem solidHarmonicSourceLowerCoefficient_pos
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ) :
    0 < solidHarmonicSourceLowerCoefficient n k r := by
  have hnreal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkreal : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hrreal : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hlast :
      0 < (r : ℝ) +
        SpherePacking.harmonicAxisParameter n k - 2 := by
    unfold SpherePacking.harmonicAxisParameter
    linarith
  unfold solidHarmonicSourceLowerCoefficient
  apply div_pos
  · exact mul_pos
      (mul_pos (by positivity) hlast)
      (Real.sqrt_pos.mpr
        (SpherePacking.solidHarmonicAxisFischerScale_pos hn k r))
  · exact mul_pos
      (Real.sqrt_pos.mpr
        (SpherePacking.solidHarmonicAxisFischerScale_pos
          hn k (r + 1)))
      (Real.sqrt_pos.mpr
        (upperChannelDenominator_pos (by omega : 0 < n) (k + r)))

theorem solidHarmonicSourceLowerCoefficient_sq
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ) :
    solidHarmonicSourceLowerCoefficient n k r ^ 2 =
      (((r : ℝ) + 1) *
        ((r : ℝ) + SpherePacking.harmonicAxisParameter n k - 2)) /
        ((2 * (r : ℝ) +
          SpherePacking.harmonicAxisParameter n k - 2) *
          upperChannelDenominator n (k + r)) := by
  have hnreal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkreal : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hrreal : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hraise :
      0 < 2 * (r : ℝ) +
        SpherePacking.harmonicAxisParameter n k - 2 := by
    unfold SpherePacking.harmonicAxisParameter
    linarith
  have hscale :=
    SpherePacking.solidHarmonicAxisFischerScale_pos hn k r
  have hscale_next :=
    SpherePacking.solidHarmonicAxisFischerScale_pos hn k (r + 1)
  have hden :=
    upperChannelDenominator_pos (by omega : 0 < n) (k + r)
  unfold solidHarmonicSourceLowerCoefficient
  rw [div_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt hscale.le,
    Real.sq_sqrt hscale_next.le,
    Real.sq_sqrt hden.le,
    SpherePacking.solidHarmonicAxisFischerScale_succ]
  field_simp [ne_of_gt hraise, ne_of_gt hscale,
    ne_of_gt hden]

theorem solidHarmonicSourceLowerIsometryCoefficient_sq
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ) :
    solidHarmonicSourceLowerIsometryCoefficient n k r ^ 2 =
      SpherePacking.Gegenbauer.betaSq n k (k + (r + 1)) := by
  have hnreal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkreal : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hrreal : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hraise :
      0 < 2 * (r : ℝ) +
        SpherePacking.harmonicAxisParameter n k - 2 := by
    unfold SpherePacking.harmonicAxisParameter
    linarith
  have hden :=
    upperChannelDenominator_pos (by omega : 0 < n) (k + r)
  have hweight := lowerChannelWeight_pos hn (k + r)
  have hmiddle :
      0 < (k : ℝ) + (r : ℝ) + (n : ℝ) - 2 := by
    linarith
  have hlowerden :
      0 < 2 * ((k : ℝ) + (r : ℝ)) + (n : ℝ) - 2 := by
    linarith
  have hupperden :
      0 < 2 * ((k : ℝ) + (r : ℝ)) + (n : ℝ) := by
    linarith
  have hfirstden :
      0 < 2 * (r : ℝ) +
        ((n : ℝ) + 2 * (k : ℝ)) - 2 := by
    linarith
  have hfirstden_rev :
      0 < (r : ℝ) * 2 +
        ((n : ℝ) + 2 * (k : ℝ)) - 2 := by
    linarith
  have hbetafirst :
      0 < (k : ℝ) + ((r : ℝ) + 1) + (n : ℝ) - 3 := by
    linarith
  have hbetasecond :
      0 < 2 * ((k : ℝ) + ((r : ℝ) + 1)) + (n : ℝ) - 2 := by
    linarith
  unfold solidHarmonicSourceLowerIsometryCoefficient
  rw [div_pow, Real.sq_sqrt hweight.le,
    solidHarmonicSourceLowerCoefficient_sq hn k r]
  unfold lowerChannelWeight upperChannelDenominator
    SpherePacking.Gegenbauer.betaSq
    SpherePacking.harmonicAxisParameter
  push_cast
  field_simp [ne_of_gt hmiddle, ne_of_gt hlowerden,
    ne_of_gt hupperden, ne_of_gt hfirstden,
    ne_of_gt hfirstden_rev,
    ne_of_gt hbetafirst, ne_of_gt hbetasecond]
  ring

theorem solidHarmonicSourceLowerIsometryCoefficient_pos
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ) :
    0 < solidHarmonicSourceLowerIsometryCoefficient n k r := by
  unfold solidHarmonicSourceLowerIsometryCoefficient
  exact div_pos
    (solidHarmonicSourceLowerCoefficient_pos hn k r)
    (Real.sqrt_pos.mpr (lowerChannelWeight_pos hn (k + r)))

theorem solidHarmonicSourceLowerIsometryCoefficient_eq_sqrt
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ) :
    solidHarmonicSourceLowerIsometryCoefficient n k r =
      Real.sqrt
        (SpherePacking.Gegenbauer.betaSq n k (k + (r + 1))) := by
  have hcoef := solidHarmonicSourceLowerIsometryCoefficient_pos hn k r
  have hsquare := solidHarmonicSourceLowerIsometryCoefficient_sq
    hn k r
  have hbeta :
      0 ≤ SpherePacking.Gegenbauer.betaSq n k (k + (r + 1)) := by
    rw [← hsquare]
    positivity
  have hroot := Real.sq_sqrt hbeta
  have hroot_nonneg := Real.sqrt_nonneg
    (SpherePacking.Gegenbauer.betaSq n k (k + (r + 1)))
  nlinarith

theorem lowerChannelIsometry_adjoint_solidHarmonicSource
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ)
    (x : SpherePacking.Euclidean n) (hx : ‖x‖ = 1)
    (p : SpherePacking.tangentHarmonicSubmodule n k x) :
    (lowerChannelIsometry hn (k + r)).toLinearMap.adjoint
        (solidHarmonicSource hn k (r + 1) x hx p) =
      Real.sqrt
          (SpherePacking.Gegenbauer.betaSq n k (k + (r + 1))) •
        SpherePacking.solidHarmonicAxisPolynomialIsometry
          hn k r x hx p := by
  apply ext_inner_left ℝ
  intro q
  calc
    ⟪q,
      (lowerChannelIsometry hn (k + r)).toLinearMap.adjoint
        (solidHarmonicSource hn k (r + 1) x hx p)⟫_ℝ =
      ⟪lowerChannelIsometry hn (k + r) q,
        solidHarmonicSource hn k (r + 1) x hx p⟫_ℝ :=
        LinearMap.adjoint_inner_right
          (lowerChannelIsometry hn (k + r)).toLinearMap q
          (solidHarmonicSource hn k (r + 1) x hx p)
    _ =
      ⟪(Real.sqrt (lowerChannelWeight n (k + r)))⁻¹ •
          lowerChannelAdjoint n (k + r) q,
        solidHarmonicSource hn k (r + 1) x hx p⟫_ℝ := by
        rfl
    _ =
      (Real.sqrt (lowerChannelWeight n (k + r)))⁻¹ *
        ⟪lowerChannelAdjoint n (k + r) q,
          solidHarmonicSource hn k (r + 1) x hx p⟫_ℝ := by
        rw [real_inner_smul_left]
    _ =
      (Real.sqrt (lowerChannelWeight n (k + r)))⁻¹ *
        ⟪q, lowerChannel n (k + r)
          (solidHarmonicSource hn k (r + 1) x hx p)⟫_ℝ := by
        have hadjoint :=
          LinearMap.adjoint_inner_left (lowerChannel n (k + r))
            (solidHarmonicSource hn k (r + 1) x hx p) q
        rw [lowerChannel_adjoint] at hadjoint
        exact congrArg
          (fun z : ℝ =>
            (Real.sqrt (lowerChannelWeight n (k + r)))⁻¹ * z)
          hadjoint
    _ =
      (Real.sqrt (lowerChannelWeight n (k + r)))⁻¹ *
        ⟪q,
          solidHarmonicSourceLowerCoefficient n k r •
            SpherePacking.solidHarmonicAxisPolynomialIsometry
              hn k r x hx p⟫_ℝ := by
        rw [lowerChannel_solidHarmonicSource hn k r x hx p]
    _ =
      solidHarmonicSourceLowerIsometryCoefficient n k r *
        ⟪q,
          SpherePacking.solidHarmonicAxisPolynomialIsometry
            hn k r x hx p⟫_ℝ := by
        rw [harmonic_inner_smul_right]
        unfold solidHarmonicSourceLowerIsometryCoefficient
        ring
    _ =
      ⟪q,
        Real.sqrt
            (SpherePacking.Gegenbauer.betaSq
              n k (k + (r + 1))) •
          SpherePacking.solidHarmonicAxisPolynomialIsometry
            hn k r x hx p⟫_ℝ := by
        rw [harmonic_inner_smul_right,
          solidHarmonicSourceLowerIsometryCoefficient_eq_sqrt
            hn k r]

end HarmonicSourceProjection

end

end SpherePacking
