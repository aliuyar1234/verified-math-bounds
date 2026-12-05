import Dobrowolski.Spherical.Upstream.Harmonics
import Dobrowolski.Spherical.Upstream.Jacobi

/-!
Finite spherical-code estimates adapted from OpenAI's ten-proofs, MetricCodes.lean.
Revision 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6. Distributed under the Apache
License, Version 2.0. See the accompanying LICENSE file.
-/

namespace SpherePacking

noncomputable section

set_option autoImplicit false

open Filter
open scoped BigOperators InnerProductSpace

abbrev CertificateFibre (n k : ℕ) :=
  Euclidean (Gegenbauer.fibreDimension n k)

abbrev CertificateAmbient (n k L : ℕ) :=
  Euclidean (truncatedHarmonicDimension n k L)

def certificateFibreBasis (n k : ℕ) :
    OrthonormalBasis (Fin (Gegenbauer.fibreDimension n k)) ℝ
      (CertificateFibre n k) :=
  EuclideanSpace.basisFun (Fin (Gegenbauer.fibreDimension n k)) ℝ

def certificateAmbientBasis (n k L : ℕ) :
    OrthonormalBasis (Fin (truncatedHarmonicDimension n k L)) ℝ
      (CertificateAmbient n k L) :=
  EuclideanSpace.basisFun (Fin (truncatedHarmonicDimension n k L)) ℝ

def isometricPackingKernel {n k L : ℕ}
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x y : Euclidean n) : ℝ :=
  mixedHilbertSchmidtKernel (certificateAmbientBasis n k L)
    (fun z => (f z).toLinearMap)
    (fun z => (f z).toLinearMap) x y

theorem isometric_mixed_kernel_eq_overlap
    {α ι ρ F E : Type*} [Fintype ι] [Fintype ρ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    (bE : OrthonormalBasis ι ℝ E)
    (bF : OrthonormalBasis ρ ℝ F)
    (f : α → F →ₗᵢ[ℝ] E) (x y : α) :
    mixedHilbertSchmidtKernel bE
      (fun z => (f z).toLinearMap)
      (fun z => (f z).toLinearMap) x y =
      finiteHilbertSchmidtKernel bF
        (fun _ : Unit => (f x).adjoint ∘ₗ (f y).toLinearMap) () () := by
  unfold mixedHilbertSchmidtKernel
  rw [finiteHilbertSchmidtKernel_eq_trace,
    finiteHilbertSchmidtKernel_eq_trace]
  simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  simpa [LinearMap.comp_assoc] using
    (LinearMap.trace_comp_comm'
      ((f x).toLinearMap ∘ₗ
        ((f x).adjoint ∘ₗ (f y).toLinearMap))
      (f y).adjoint).symm

theorem isometric_mixed_kernel_nonneg
    {α ι ρ F E : Type*} [Fintype ι] [Fintype ρ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    (bE : OrthonormalBasis ι ℝ E)
    (bF : OrthonormalBasis ρ ℝ F)
    (f : α → F →ₗᵢ[ℝ] E) (x y : α) :
    0 ≤ mixedHilbertSchmidtKernel bE
      (fun z => (f z).toLinearMap)
      (fun z => (f z).toLinearMap) x y := by
  rw [isometric_mixed_kernel_eq_overlap bE bF f x y]
  unfold finiteHilbertSchmidtKernel
  exact Finset.sum_nonneg (fun i _ => real_inner_self_nonneg)

theorem isometric_mixed_kernel_diag
    {α ι ρ F E : Type*} [Fintype ι] [Fintype ρ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    (bE : OrthonormalBasis ι ℝ E)
    (bF : OrthonormalBasis ρ ℝ F)
    (f : α → F →ₗᵢ[ℝ] E) (x : α) :
    mixedHilbertSchmidtKernel bE
      (fun z => (f z).toLinearMap)
      (fun z => (f z).toLinearMap) x x =
      (Module.finrank ℝ F : ℝ) := by
  rw [isometric_mixed_kernel_eq_overlap bE bF f x x,
    finiteHilbertSchmidtKernel_eq_trace,
    (f x).adjoint_comp_self']
  simp [LinearMap.trace_id]

abbrev CertificateDegreeAmbient (n k L : ℕ)
    (i : Jacobi.Index k L) :=
  Euclidean (Gegenbauer.harmonicDimension n (k + i.val))

def finiteGramRecurrenceWeight
    (n k L : ℕ) (v : Jacobi.Space k L)
    (i : Jacobi.Index k L) : ℝ :=
  Real.sqrt (Gegenbauer.harmonicDimension n (k + i.val) : ℝ) * v i

def finiteGramRecurrenceNormalization
    (n k L : ℕ) (v : Jacobi.Space k L) : ℝ :=
  ∑ i : Jacobi.Index k L, finiteGramRecurrenceWeight n k L v i

def finiteGramFibreAmplitude
    (n k L : ℕ) (v : Jacobi.Space k L)
    (i : Jacobi.Index k L) : ℝ :=
  Real.sqrt
    (finiteGramRecurrenceWeight n k L v i /
      finiteGramRecurrenceNormalization n k L v)

def finiteGramFibreAmplitudeVector
    (n k L : ℕ) (v : Jacobi.Space k L) : Jacobi.Space k L :=
  WithLp.toLp 2 (finiteGramFibreAmplitude n k L v)

theorem finiteGramRecurrenceWeight_nonneg
    (n k L : ℕ) (v : Jacobi.Space k L)
    (hv : ∀ i : Jacobi.Index k L, 0 ≤ v i)
    (i : Jacobi.Index k L) :
    0 ≤ finiteGramRecurrenceWeight n k L v i := by
  unfold finiteGramRecurrenceWeight
  exact mul_nonneg (Real.sqrt_nonneg _) (hv i)

theorem finiteGramRecurrenceNormalization_pos
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (v : Jacobi.Space k L) (hunit : ‖v‖ = 1)
    (hv : ∀ i : Jacobi.Index k L, 0 ≤ v i) :
    0 < finiteGramRecurrenceNormalization n k L v := by
  classical
  have hvzero : v ≠ 0 := by
    intro hzero
    simp [hzero] at hunit
  obtain ⟨i, hi⟩ : ∃ i : Jacobi.Index k L, 0 < v i := by
    by_contra hnone
    simp only [not_exists, not_lt] at hnone
    apply hvzero
    apply PiLp.ext
    intro i
    change v i = 0
    exact le_antisymm (hnone i) (hv i)
  have hdimension :
      0 < (Gegenbauer.harmonicDimension n (k + i.val) : ℝ) := by
    exact_mod_cast Gegenbauer.harmonicDimension_pos
      (by omega : 2 ≤ n) (k + i.val)
  unfold finiteGramRecurrenceNormalization
  apply Finset.sum_pos'
  · intro j hj
    exact finiteGramRecurrenceWeight_nonneg n k L v hv j
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_pos (Real.sqrt_pos.2 hdimension) hi

theorem finiteGramFibreAmplitude_sq
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (v : Jacobi.Space k L) (hunit : ‖v‖ = 1)
    (hv : ∀ i : Jacobi.Index k L, 0 ≤ v i)
    (i : Jacobi.Index k L) :
    finiteGramFibreAmplitude n k L v i ^ 2 =
      finiteGramRecurrenceWeight n k L v i /
        finiteGramRecurrenceNormalization n k L v := by
  unfold finiteGramFibreAmplitude
  apply Real.sq_sqrt
  exact div_nonneg
    (finiteGramRecurrenceWeight_nonneg n k L v hv i)
    (finiteGramRecurrenceNormalization_pos hn k L v hunit hv).le

theorem finiteGramFibreAmplitude_sq_sum
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (v : Jacobi.Space k L) (hunit : ‖v‖ = 1)
    (hv : ∀ i : Jacobi.Index k L, 0 ≤ v i) :
    (∑ i : Jacobi.Index k L,
      finiteGramFibreAmplitude n k L v i ^ 2) = 1 := by
  simp_rw [finiteGramFibreAmplitude_sq hn k L v hunit hv]
  rw [← Finset.sum_div]
  change
    finiteGramRecurrenceNormalization n k L v /
      finiteGramRecurrenceNormalization n k L v = 1
  exact div_self
    (finiteGramRecurrenceNormalization_pos hn k L v hunit hv).ne'

theorem finiteGramFibreAmplitudeVector_unit
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (v : Jacobi.Space k L) (hunit : ‖v‖ = 1)
    (hv : ∀ i : Jacobi.Index k L, 0 ≤ v i) :
    ‖finiteGramFibreAmplitudeVector n k L v‖ = 1 := by
  have hsum :
      (∑ i : Jacobi.Index k L,
        finiteGramFibreAmplitudeVector n k L v i ^ 2) = 1 := by
    simpa [finiteGramFibreAmplitudeVector] using
      finiteGramFibreAmplitude_sq_sum hn k L v hunit hv
  rw [← EuclideanSpace.real_norm_sq_eq] at hsum
  nlinarith [norm_nonneg (finiteGramFibreAmplitudeVector n k L v)]

structure FiniteGramCertificate (n k L : ℕ) where
  weights : Jacobi.Space k L
  weights_unit : ‖weights‖ = 1
  weights_eigenvector :
    Jacobi.operator n k L weights =
      Jacobi.topEigenvalue n k L • weights
  weights_nonneg : ∀ i : Jacobi.Index k L, 0 ≤ weights i
  fibreAmplitudes : Jacobi.Space k L
  fibreAmplitudes_eq : ∀ i : Jacobi.Index k L,
    fibreAmplitudes i = finiteGramFibreAmplitude n k L weights i
  fibreAmplitudes_unit : ‖fibreAmplitudes‖ = 1
  degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
    CertificateFibre n k →ₗᵢ[ℝ] CertificateDegreeAmbient n k L i
  degreeInjection : (i : Jacobi.Index k L) →
    CertificateDegreeAmbient n k L i →ₗᵢ[ℝ]
      CertificateAmbient n k L
  degree_orthogonal : ∀ (i j : Jacobi.Index k L), i ≠ j →
    ∀ (u : CertificateDegreeAmbient n k L i)
      (v : CertificateDegreeAmbient n k L j),
      ⟪degreeInjection i u, degreeInjection j v⟫_ℝ = 0
  fibre : Euclidean n →
    CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L
  fibre_eq_weighted_degree : ∀ (x : Euclidean n)
      (v : CertificateFibre n k),
    fibre x v = ∑ i : Jacobi.Index k L,
      fibreAmplitudes i • degreeInjection i (degreeFibre i x v)
  coordinateDimension : ℕ
  lift : Euclidean n → CertificateFibre n k →ₗ[ℝ]
    Euclidean coordinateDimension
  bulk : Euclidean n → CertificateFibre n k →ₗ[ℝ]
    Euclidean coordinateDimension
  boundary : Euclidean n → CertificateFibre n k →ₗ[ℝ]
    Euclidean coordinateDimension
  remainder : Euclidean n → CertificateFibre n k →ₗ[ℝ]
    Euclidean coordinateDimension
  spectralCoefficient : ℝ
  spectralCoefficient_sq :
    spectralCoefficient ^ 2 = Jacobi.topEigenvalue n k L
  decomposition : ∀ x ∈ unitSphere n,
    lift x = spectralCoefficient • bulk x +
      (1 : ℝ) • boundary x + remainder x
  lift_kernel : ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
    finiteHilbertSchmidtKernel (certificateFibreBasis n k)
      lift x y =
      ⟪x, y⟫_ℝ * isometricPackingKernel fibre x y
  bulk_kernel : ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
    finiteHilbertSchmidtKernel (certificateFibreBasis n k)
      bulk x y = isometricPackingKernel fibre x y
  bulk_boundary_orthogonal :
    ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
      ∀ i : Fin (Gegenbauer.fibreDimension n k),
        ⟪bulk x (certificateFibreBasis n k i),
          boundary y (certificateFibreBasis n k i)⟫_ℝ = 0
  bulk_remainder_orthogonal :
    ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
      ∀ i : Fin (Gegenbauer.fibreDimension n k),
        ⟪bulk x (certificateFibreBasis n k i),
          remainder y (certificateFibreBasis n k i)⟫_ℝ = 0
  boundary_remainder_orthogonal :
    ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
      ∀ i : Fin (Gegenbauer.fibreDimension n k),
        ⟪boundary x (certificateFibreBasis n k i),
          remainder y (certificateFibreBasis n k i)⟫_ℝ = 0

def auxiliaryFiniteGramKernel {n k L : ℕ}
    (certificate : FiniteGramCertificate n k L) (s : ℝ)
    (x y : Euclidean n) : ℝ :=
  (⟪x, y⟫_ℝ - s) *
    isometricPackingKernel certificate.fibre x y

theorem finiteGramCertificate_shift_identity
    {n k L : ℕ} (certificate : FiniteGramCertificate n k L)
    {x y : Euclidean n}
    (hx : x ∈ unitSphere n) (hy : y ∈ unitSphere n) :
    (⟪x, y⟫_ℝ - Jacobi.topEigenvalue n k L) *
        isometricPackingKernel certificate.fibre x y =
      finiteHilbertSchmidtKernel (certificateFibreBasis n k)
        certificate.boundary x y +
      finiteHilbertSchmidtKernel (certificateFibreBasis n k)
        certificate.remainder x y := by
  let S := {z : Euclidean n // z ∈ unitSphere n}
  have hthree := finiteHilbertSchmidtKernel_three_channel
    (certificateFibreBasis n k)
    (fun z : S => certificate.bulk z.val)
    (fun z : S => certificate.boundary z.val)
    (fun z : S => certificate.remainder z.val)
    certificate.spectralCoefficient (1 : ℝ)
    (fun u v i => certificate.bulk_boundary_orthogonal
      u.val u.property v.val v.property i)
    (fun u v i => certificate.bulk_remainder_orthogonal
      u.val u.property v.val v.property i)
    (fun u v i => certificate.boundary_remainder_orthogonal
      u.val u.property v.val v.property i)
    (⟨x, hx⟩ : S) (⟨y, hy⟩ : S)
  have hdecomp :
      finiteHilbertSchmidtKernel (certificateFibreBasis n k)
        certificate.lift x y =
        certificate.spectralCoefficient ^ 2 *
          finiteHilbertSchmidtKernel (certificateFibreBasis n k)
            certificate.bulk x y +
        finiteHilbertSchmidtKernel (certificateFibreBasis n k)
          certificate.boundary x y +
        finiteHilbertSchmidtKernel (certificateFibreBasis n k)
          certificate.remainder x y := by
    unfold finiteHilbertSchmidtKernel
    rw [certificate.decomposition x hx,
      certificate.decomposition y hy]
    simpa [finiteHilbertSchmidtKernel] using hthree
  rw [certificate.lift_kernel x hx y hy,
    certificate.bulk_kernel x hx y hy,
    certificate.spectralCoefficient_sq] at hdecomp
  linarith

theorem isometricPackingKernel_nonneg
    {n k L : ℕ}
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x y : Euclidean n) :
    0 ≤ isometricPackingKernel f x y := by
  exact isometric_mixed_kernel_nonneg
    (certificateAmbientBasis n k L)
    (certificateFibreBasis n k) f x y

theorem isometricPackingKernel_diag
    {n k L : ℕ}
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x : Euclidean n) :
    isometricPackingKernel f x x =
      (Gegenbauer.fibreDimension n k : ℝ) := by
  simpa [isometricPackingKernel, finrank_euclideanSpace_fin] using
    isometric_mixed_kernel_diag
      (certificateAmbientBasis n k L)
      (certificateFibreBasis n k) f x

theorem isometricPackingKernel_trace_cauchy
    {n k L : ℕ}
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (C : Finset (Euclidean n)) :
    ((C.card : ℝ) * (Gegenbauer.fibreDimension n k : ℝ)) ^ 2 ≤
      (truncatedHarmonicDimension n k L : ℝ) *
        ∑ x ∈ C, ∑ y ∈ C, isometricPackingKernel f x y := by
  simpa [isometricPackingKernel, finrank_euclideanSpace_fin] using
    isometric_mixed_gram_trace_cauchy
      (certificateAmbientBasis n k L) C f

theorem finiteGramCertificate_shift_sum_nonnegative
    {n k L : ℕ} {s : ℝ}
    (certificate : FiniteGramCertificate n k L)
    (C : SphericalCode n s) :
    0 ≤ ∑ x ∈ C.points, ∑ y ∈ C.points,
      (⟪x, y⟫_ℝ - Jacobi.topEigenvalue n k L) *
        isometricPackingKernel certificate.fibre x y := by
  have hboundary :
      0 ≤ ∑ x ∈ C.points, ∑ y ∈ C.points,
        finiteHilbertSchmidtKernel (certificateFibreBasis n k)
          certificate.boundary x y := by
    simpa using
      finiteHilbertSchmidtKernel_positive (certificateFibreBasis n k)
        certificate.boundary C.points (fun _ => (1 : ℝ))
  have hremainder :
      0 ≤ ∑ x ∈ C.points, ∑ y ∈ C.points,
        finiteHilbertSchmidtKernel (certificateFibreBasis n k)
          certificate.remainder x y := by
    simpa using
      finiteHilbertSchmidtKernel_positive (certificateFibreBasis n k)
        certificate.remainder C.points (fun _ => (1 : ℝ))
  calc
    0 ≤
        (∑ x ∈ C.points, ∑ y ∈ C.points,
          finiteHilbertSchmidtKernel (certificateFibreBasis n k)
            certificate.boundary x y) +
        (∑ x ∈ C.points, ∑ y ∈ C.points,
          finiteHilbertSchmidtKernel (certificateFibreBasis n k)
            certificate.remainder x y) :=
      add_nonneg hboundary hremainder
    _ = ∑ x ∈ C.points, ∑ y ∈ C.points,
        (⟪x, y⟫_ℝ - Jacobi.topEigenvalue n k L) *
          isometricPackingKernel certificate.fibre x y := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      symm
      exact finiteGramCertificate_shift_identity certificate
        (C.unit_norm x hx) (C.unit_norm y hy)

theorem finiteGramCertificate_auxiliary_sum_lower
    {n k L : ℕ} {s : ℝ}
    (certificate : FiniteGramCertificate n k L)
    (C : SphericalCode n s) :
    (Jacobi.topEigenvalue n k L - s) *
        (∑ x ∈ C.points, ∑ y ∈ C.points,
          isometricPackingKernel certificate.fibre x y) ≤
      ∑ x ∈ C.points, ∑ y ∈ C.points,
        auxiliaryFiniteGramKernel certificate s x y := by
  have hshift := finiteGramCertificate_shift_sum_nonnegative
    certificate C
  calc
    (Jacobi.topEigenvalue n k L - s) *
        (∑ x ∈ C.points, ∑ y ∈ C.points,
          isometricPackingKernel certificate.fibre x y) ≤
      (Jacobi.topEigenvalue n k L - s) *
        (∑ x ∈ C.points, ∑ y ∈ C.points,
          isometricPackingKernel certificate.fibre x y) +
      (∑ x ∈ C.points, ∑ y ∈ C.points,
        (⟪x, y⟫_ℝ - Jacobi.topEigenvalue n k L) *
          isometricPackingKernel certificate.fibre x y) :=
        le_add_of_nonneg_right hshift
    _ = ∑ x ∈ C.points, ∑ y ∈ C.points,
        auxiliaryFiniteGramKernel certificate s x y := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      unfold auxiliaryFiniteGramKernel
      ring

theorem finiteGramCertificate_sphericalCode_bound
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k ≤ L)
    (certificate : FiniteGramCertificate n k L)
    {s : ℝ} (hs : s ≤ 1)
    (hgap : s < Jacobi.topEigenvalue n k L)
    (C : SphericalCode n s) :
    (C.points.card : ℝ) ≤
      ((1 - s) / (Jacobi.topEigenvalue n k L - s)) *
        ((truncatedHarmonicDimension n k L : ℝ) /
          (Gegenbauer.fibreDimension n k : ℝ)) := by
  have hd : 0 < (Gegenbauer.fibreDimension n k : ℝ) := by
    exact_mod_cast Gegenbauer.fibreDimension_pos hn k
  have hDnat : 0 < truncatedHarmonicDimension n k L :=
    lt_of_lt_of_le
      (Gegenbauer.harmonicDimension_pos (by omega : 2 ≤ n) k)
      (harmonicDimension_le_truncated n k L hkl)
  have hD : 0 < (truncatedHarmonicDimension n k L : ℝ) := by
    exact_mod_cast hDnat
  have hgap' : 0 < Jacobi.topEigenvalue n k L - s :=
    sub_pos.mpr hgap
  have htrace :=
    isometricPackingKernel_trace_cauchy certificate.fibre C.points
  have hnormalized :
      (C.points.card : ℝ) ^ 2 *
          (Gegenbauer.fibreDimension n k : ℝ) ^ 2 /
          (truncatedHarmonicDimension n k L : ℝ) ≤
        ∑ x ∈ C.points, ∑ y ∈ C.points,
          isometricPackingKernel certificate.fibre x y := by
    apply (div_le_iff₀ hD).2
    nlinarith [htrace]
  have hpositive :
      (C.points.card : ℝ) ^ 2 *
        ((Jacobi.topEigenvalue n k L - s) *
          (Gegenbauer.fibreDimension n k : ℝ) ^ 2 /
          (truncatedHarmonicDimension n k L : ℝ)) ≤
        ∑ x ∈ C.points, ∑ y ∈ C.points,
          auxiliaryFiniteGramKernel certificate s x y := by
    calc
      (C.points.card : ℝ) ^ 2 *
          ((Jacobi.topEigenvalue n k L - s) *
            (Gegenbauer.fibreDimension n k : ℝ) ^ 2 /
            (truncatedHarmonicDimension n k L : ℝ)) =
        (Jacobi.topEigenvalue n k L - s) *
          ((C.points.card : ℝ) ^ 2 *
            (Gegenbauer.fibreDimension n k : ℝ) ^ 2 /
            (truncatedHarmonicDimension n k L : ℝ)) := by
          ring
      _ ≤ (Jacobi.topEigenvalue n k L - s) *
          (∑ x ∈ C.points, ∑ y ∈ C.points,
            isometricPackingKernel certificate.fibre x y) :=
          mul_le_mul_of_nonneg_left hnormalized hgap'.le
      _ ≤ ∑ x ∈ C.points, ∑ y ∈ C.points,
          auxiliaryFiniteGramKernel certificate s x y :=
        finiteGramCertificate_auxiliary_sum_lower certificate C
  have hc :
      0 < (Jacobi.topEigenvalue n k L - s) *
        (Gegenbauer.fibreDimension n k : ℝ) ^ 2 /
        (truncatedHarmonicDimension n k L : ℝ) :=
    div_pos (mul_pos hgap' (sq_pos_of_pos hd)) hD
  have hB :
      0 ≤ (1 - s) * (Gegenbauer.fibreDimension n k : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hs) hd.le
  have hdiag : ∀ x ∈ C.points,
      auxiliaryFiniteGramKernel certificate s x x ≤
        (1 - s) * (Gegenbauer.fibreDimension n k : ℝ) := by
    intro x hx
    simp [auxiliaryFiniteGramKernel, C.unit_norm x hx,
      isometricPackingKernel_diag]
  have hoff : ∀ x ∈ C.points, ∀ y ∈ C.points, x ≠ y →
      auxiliaryFiniteGramKernel certificate s x y ≤ 0 := by
    intro x hx y hy hxy
    unfold auxiliaryFiniteGramKernel
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (C.inner_le x hx y hy hxy))
      (isometricPackingKernel_nonneg certificate.fibre x y)
  have hbound := finite_linear_programming_bound C.points
    (auxiliaryFiniteGramKernel certificate s)
    hc hB hdiag hoff hpositive
  calc
    (C.points.card : ℝ) ≤
        ((1 - s) * (Gegenbauer.fibreDimension n k : ℝ)) /
          ((Jacobi.topEigenvalue n k L - s) *
            (Gegenbauer.fibreDimension n k : ℝ) ^ 2 /
            (truncatedHarmonicDimension n k L : ℝ)) := hbound
    _ = ((1 - s) / (Jacobi.topEigenvalue n k L - s)) *
        ((truncatedHarmonicDimension n k L : ℝ) /
          (Gegenbauer.fibreDimension n k : ℝ)) := by
      field_simp [hd.ne', hD.ne', hgap'.ne']

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HarmonicCertificateAssembly

abbrev DegreeBlockIndex (n k L : ℕ) :=
  Σ i : Jacobi.Index k L,
    Fin (Gegenbauer.harmonicDimension n (k + i.val))

abbrev DegreeBlockPi (n k L : ℕ) :=
  PiLp 2 (fun i : Jacobi.Index k L =>
    CertificateDegreeAmbient n k L i)

theorem degreeBlock_dimension_sum
    (n k L : ℕ) (hkl : k ≤ L) :
    (∑ i : Jacobi.Index k L,
      Gegenbauer.harmonicDimension n (k + i.val)) =
      truncatedHarmonicDimension n k L := by
  classical
  unfold truncatedHarmonicDimension
  refine Finset.sum_bij (fun i _ => k + i.val) ?_ ?_ ?_ ?_
  · intro i hi
    apply Finset.mem_Icc.mpr
    constructor
    · change k ≤ k + i.val
      omega
    · have hival := i.isLt
      change k + i.val ≤ L
      omega
  · intro i hi j hj hij
    change k + i.val = k + j.val at hij
    apply Fin.ext
    omega
  · intro j hj
    obtain ⟨hkj, hjL⟩ := Finset.mem_Icc.mp hj
    refine ⟨⟨j - k, ?_⟩, Finset.mem_univ _, ?_⟩
    · omega
    · change k + (j - k) = j
      omega
  · intro i hi
    rfl

theorem degreeBlockIndex_card
    (n k L : ℕ) (hkl : k ≤ L) :
    Fintype.card (DegreeBlockIndex n k L) =
      truncatedHarmonicDimension n k L := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact degreeBlock_dimension_sum n k L hkl

def degreeBlockIndexEquiv
    (n k L : ℕ) (hkl : k ≤ L) :
    DegreeBlockIndex n k L ≃
      Fin (truncatedHarmonicDimension n k L) :=
  Fintype.equivOfCardEq (by
    simpa using degreeBlockIndex_card n k L hkl)

def degreeBlockReindex
    (n k L : ℕ) (hkl : k ≤ L) :
    EuclideanSpace ℝ (DegreeBlockIndex n k L) ≃ₗᵢ[ℝ]
      CertificateAmbient n k L :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (degreeBlockIndexEquiv n k L hkl)

def degreeBlockSingle
    (n k L : ℕ) (i : Jacobi.Index k L) :
    CertificateDegreeAmbient n k L i →ₗᵢ[ℝ]
      DegreeBlockPi n k L := by
  classical
  refine
    { toLinearMap :=
        { toFun := fun v => PiLp.single 2 i v
          map_add' := fun v w => PiLp.single_add 2 i
          map_smul' := ?_ }
      norm_map' := ?_ }
  · intro c v
    apply PiLp.ext
    intro j
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji]
  · intro v
    exact PiLp.norm_single 2
      (fun j : Jacobi.Index k L =>
        CertificateDegreeAmbient n k L j) i v

def degreeBlockFlatten (n k L : ℕ) :
    DegreeBlockPi n k L ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (DegreeBlockIndex n k L) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2
    (fun (i : Jacobi.Index k L)
      (_ : Fin (Gegenbauer.harmonicDimension n (k + i.val))) =>
        ℝ)).symm

def degreeBlockTransport
    (n k L : ℕ) (hkl : k ≤ L) :
    DegreeBlockPi n k L →ₗᵢ[ℝ]
      CertificateAmbient n k L :=
  (degreeBlockReindex n k L hkl).toLinearIsometry.comp
    (degreeBlockFlatten n k L).toLinearIsometry

def degreeBlockInclusion
    (n k L : ℕ) (hkl : k ≤ L) (i : Jacobi.Index k L) :
    CertificateDegreeAmbient n k L i →ₗᵢ[ℝ]
      CertificateAmbient n k L :=
  (degreeBlockTransport n k L hkl).comp
    (degreeBlockSingle n k L i)

theorem degreeBlockSingle_orthogonal
    (n k L : ℕ) (i j : Jacobi.Index k L) (hij : i ≠ j)
    (u : CertificateDegreeAmbient n k L i)
    (v : CertificateDegreeAmbient n k L j) :
    ⟪degreeBlockSingle n k L i u,
      degreeBlockSingle n k L j v⟫_ℝ = 0 := by
  classical
  change ⟪PiLp.single 2 i u, PiLp.single 2 j v⟫_ℝ = 0
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro r hr
  by_cases hri : r = i
  · subst r
    simp [hij]
  · simp [hri]

theorem degreeBlockInclusion_orthogonal
    (n k L : ℕ) (hkl : k ≤ L)
    (i j : Jacobi.Index k L) (hij : i ≠ j)
    (u : CertificateDegreeAmbient n k L i)
    (v : CertificateDegreeAmbient n k L j) :
    ⟪degreeBlockInclusion n k L hkl i u,
      degreeBlockInclusion n k L hkl j v⟫_ℝ = 0 := by
  change
    ⟪degreeBlockTransport n k L hkl
        (degreeBlockSingle n k L i u),
      degreeBlockTransport n k L hkl
        (degreeBlockSingle n k L j v)⟫_ℝ = 0
  rw [(degreeBlockTransport n k L hkl).inner_map_map]
  exact degreeBlockSingle_orthogonal n k L i j hij u v

def weightedDegreeLinearMap
    (n k L : ℕ) (hkl : k ≤ L)
    (weights : Jacobi.Space k L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (x : Euclidean n) :
    CertificateFibre n k →ₗ[ℝ] CertificateAmbient n k L :=
  ∑ i : Jacobi.Index k L, weights i •
    ((degreeBlockInclusion n k L hkl i).toLinearMap ∘ₗ
      (degreeFibre i x).toLinearMap)

@[simp] theorem weightedDegreeLinearMap_apply
    (n k L : ℕ) (hkl : k ≤ L)
    (weights : Jacobi.Space k L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (x : Euclidean n) (v : CertificateFibre n k) :
    weightedDegreeLinearMap n k L hkl weights degreeFibre x v =
      ∑ i : Jacobi.Index k L, weights i •
        degreeBlockInclusion n k L hkl i (degreeFibre i x v) := by
  simp [weightedDegreeLinearMap]

theorem weightedDegreeLinearMap_inner
    (n k L : ℕ) (hkl : k ≤ L)
    (weights : Jacobi.Space k L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (x : Euclidean n) (v w : CertificateFibre n k) :
    ⟪weightedDegreeLinearMap n k L hkl weights degreeFibre x v,
      weightedDegreeLinearMap n k L hkl weights degreeFibre x w⟫_ℝ =
      (∑ i : Jacobi.Index k L, weights i ^ 2) * ⟪v, w⟫_ℝ := by
  classical
  rw [weightedDegreeLinearMap_apply,
    weightedDegreeLinearMap_apply, sum_inner]
  simp_rw [inner_sum]
  calc
    (∑ i : Jacobi.Index k L,
      ∑ j : Jacobi.Index k L,
        ⟪weights i • degreeBlockInclusion n k L hkl i
            (degreeFibre i x v),
          weights j • degreeBlockInclusion n k L hkl j
            (degreeFibre j x w)⟫_ℝ) =
        ∑ i : Jacobi.Index k L, weights i ^ 2 * ⟪v, w⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_smul_right,
          (degreeBlockInclusion n k L hkl i).inner_map_map,
          (degreeFibre i x).inner_map_map]
        ring
      · intro j hj hji
        rw [real_inner_smul_left, real_inner_smul_right,
          degreeBlockInclusion_orthogonal n k L hkl i j hji.symm]
        ring
      · simp
    _ = (∑ i : Jacobi.Index k L, weights i ^ 2) * ⟪v, w⟫_ℝ := by
      rw [Finset.sum_mul]

theorem weightedDegreeLinearMap_inner_of_unit
    (n k L : ℕ) (hkl : k ≤ L)
    (weights : Jacobi.Space k L) (hweights : ‖weights‖ = 1)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (x : Euclidean n) (v w : CertificateFibre n k) :
    ⟪weightedDegreeLinearMap n k L hkl weights degreeFibre x v,
      weightedDegreeLinearMap n k L hkl weights degreeFibre x w⟫_ℝ =
      ⟪v, w⟫_ℝ := by
  rw [weightedDegreeLinearMap_inner,
    Perron.unit_coordinate_sq_sum hweights, one_mul]

def weightedDegreeIsometry
    (n k L : ℕ) (hkl : k ≤ L)
    (weights : Jacobi.Space k L) (hweights : ‖weights‖ = 1)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (x : Euclidean n) :
    CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L where
  toLinearMap := weightedDegreeLinearMap n k L hkl
    weights degreeFibre x
  norm_map' := by
    intro v
    simpa only [norm_eq_sqrt_real_inner] using
      congrArg Real.sqrt
        (weightedDegreeLinearMap_inner_of_unit n k L hkl
          weights hweights degreeFibre x v v)

@[simp] theorem weightedDegreeIsometry_apply
    (n k L : ℕ) (hkl : k ≤ L)
    (weights : Jacobi.Space k L) (hweights : ‖weights‖ = 1)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (x : Euclidean n) (v : CertificateFibre n k) :
    weightedDegreeIsometry n k L hkl weights hweights degreeFibre x v =
      ∑ i : Jacobi.Index k L, weights i •
        degreeBlockInclusion n k L hkl i (degreeFibre i x v) := by
  exact weightedDegreeLinearMap_apply n k L hkl weights degreeFibre x v

def harmonicPerronWeights
    (n k L : ℕ) (hn : 3 ≤ n) : Jacobi.Space k L :=
  Classical.choose (Perron.exists_nonnegative_unit_topEigenvector
    hn k L)

theorem harmonicPerronWeights_unit
    (n k L : ℕ) (hn : 3 ≤ n) :
    ‖harmonicPerronWeights n k L hn‖ = 1 :=
  (Classical.choose_spec
    (Perron.exists_nonnegative_unit_topEigenvector hn k L)).1

theorem harmonicPerronWeights_eigenvector
    (n k L : ℕ) (hn : 3 ≤ n) :
    Jacobi.operator n k L (harmonicPerronWeights n k L hn) =
      Jacobi.topEigenvalue n k L •
        harmonicPerronWeights n k L hn :=
  (Classical.choose_spec
    (Perron.exists_nonnegative_unit_topEigenvector hn k L)).2.1

theorem harmonicPerronWeights_nonneg
    (n k L : ℕ) (hn : 3 ≤ n) (i : Jacobi.Index k L) :
    0 ≤ harmonicPerronWeights n k L hn i :=
  (Classical.choose_spec
    (Perron.exists_nonnegative_unit_topEigenvector hn k L)).2.2 i

def harmonicRecurrenceWeight
    (n k L : ℕ) (hn : 3 ≤ n)
    (i : Jacobi.Index k L) : ℝ :=
  finiteGramRecurrenceWeight n k L
    (harmonicPerronWeights n k L hn) i

def harmonicRecurrenceNormalization
    (n k L : ℕ) (hn : 3 ≤ n) : ℝ :=
  finiteGramRecurrenceNormalization n k L
    (harmonicPerronWeights n k L hn)

theorem harmonicRecurrenceNormalization_pos
    (n k L : ℕ) (hn : 3 ≤ n) :
    0 < harmonicRecurrenceNormalization n k L hn := by
  exact finiteGramRecurrenceNormalization_pos hn k L
    (harmonicPerronWeights n k L hn)
    (harmonicPerronWeights_unit n k L hn)
    (harmonicPerronWeights_nonneg n k L hn)

def harmonicFibreAmplitudes
    (n k L : ℕ) (hn : 3 ≤ n) : Jacobi.Space k L :=
  finiteGramFibreAmplitudeVector n k L
    (harmonicPerronWeights n k L hn)

theorem harmonicFibreAmplitudes_unit
    (n k L : ℕ) (hn : 3 ≤ n) :
    ‖harmonicFibreAmplitudes n k L hn‖ = 1 := by
  exact finiteGramFibreAmplitudeVector_unit hn k L
    (harmonicPerronWeights n k L hn)
    (harmonicPerronWeights_unit n k L hn)
    (harmonicPerronWeights_nonneg n k L hn)

@[simp] theorem harmonicFibreAmplitudes_apply
    (n k L : ℕ) (hn : 3 ≤ n) (i : Jacobi.Index k L) :
    harmonicFibreAmplitudes n k L hn i =
      finiteGramFibreAmplitude n k L
        (harmonicPerronWeights n k L hn) i := by
  rfl

theorem harmonicFibreAmplitudes_sq
    (n k L : ℕ) (hn : 3 ≤ n) (i : Jacobi.Index k L) :
    harmonicFibreAmplitudes n k L hn i ^ 2 =
      harmonicRecurrenceWeight n k L hn i /
        harmonicRecurrenceNormalization n k L hn := by
  exact finiteGramFibreAmplitude_sq hn k L
    (harmonicPerronWeights n k L hn)
    (harmonicPerronWeights_unit n k L hn)
    (harmonicPerronWeights_nonneg n k L hn) i

def harmonicWeightedFibre
    (n k L : ℕ) (hn : 3 ≤ n) (hkl : k ≤ L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i) :
    Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L :=
  fun x => weightedDegreeIsometry n k L hkl
    (harmonicFibreAmplitudes n k L hn)
    (harmonicFibreAmplitudes_unit n k L hn)
    degreeFibre x

@[simp] theorem harmonicWeightedFibre_apply
    (n k L : ℕ) (hn : 3 ≤ n) (hkl : k ≤ L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (x : Euclidean n) (v : CertificateFibre n k) :
    harmonicWeightedFibre n k L hn hkl degreeFibre x v =
      ∑ i : Jacobi.Index k L,
        harmonicFibreAmplitudes n k L hn i •
          degreeBlockInclusion n k L hkl i
            (degreeFibre i x v) := by
  exact weightedDegreeIsometry_apply n k L hkl
    (harmonicFibreAmplitudes n k L hn)
    (harmonicFibreAmplitudes_unit n k L hn)
    degreeFibre x v

def harmonicPolynomialEuclideanEquiv
    (n m : ℕ) (hn : 0 < n) :
    harmonicHomogeneousSubmodule n m ≃ₗᵢ[ℝ]
      Euclidean (Gegenbauer.harmonicDimension n m) :=
  ((stdOrthonormalBasis ℝ (harmonicHomogeneousSubmodule n m)).reindex
    (finCongr (finrank_harmonicHomogeneousSubmodule hn m))).repr

def harmonicDegreeEuclideanEquiv
    (n k L : ℕ) (hn : 0 < n) (i : Jacobi.Index k L) :
    harmonicHomogeneousSubmodule n (k + i.val) ≃ₗᵢ[ℝ]
      CertificateDegreeAmbient n k L i :=
  harmonicPolynomialEuclideanEquiv n (k + i.val) hn

def tangentPolynomialEuclideanEquiv
    (n k : ℕ) (x : Euclidean n)
    (hdimension :
      Module.finrank ℝ (tangentHarmonicSubmodule n k x) =
        Gegenbauer.fibreDimension n k) :
    tangentHarmonicSubmodule n k x ≃ₗᵢ[ℝ]
      CertificateFibre n k := by
  letI : FiniteDimensional ℝ
      (tangentHarmonicSubmodule n k x) :=
    Fischer.tangent_finiteDimensional n k x
  exact
    ((stdOrthonormalBasis ℝ
      (tangentHarmonicSubmodule n k x)).reindex
        (finCongr hdimension)).repr

structure HarmonicCoordinateData
    (n k L : ℕ)
    (fibre : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L) where
  coordinateDimension : ℕ
  lift : Euclidean n → CertificateFibre n k →ₗ[ℝ]
    Euclidean coordinateDimension
  bulk : Euclidean n → CertificateFibre n k →ₗ[ℝ]
    Euclidean coordinateDimension
  boundary : Euclidean n → CertificateFibre n k →ₗ[ℝ]
    Euclidean coordinateDimension
  remainder : Euclidean n → CertificateFibre n k →ₗ[ℝ]
    Euclidean coordinateDimension
  spectralCoefficient : ℝ
  spectralCoefficient_sq :
    spectralCoefficient ^ 2 = Jacobi.topEigenvalue n k L
  decomposition : ∀ x ∈ unitSphere n,
    lift x = spectralCoefficient • bulk x +
      (1 : ℝ) • boundary x + remainder x
  lift_kernel : ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
    finiteHilbertSchmidtKernel (certificateFibreBasis n k)
      lift x y = ⟪x, y⟫_ℝ * isometricPackingKernel fibre x y
  bulk_kernel : ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
    finiteHilbertSchmidtKernel (certificateFibreBasis n k)
      bulk x y = isometricPackingKernel fibre x y
  bulk_boundary_orthogonal :
    ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
      ∀ i : Fin (Gegenbauer.fibreDimension n k),
        ⟪bulk x (certificateFibreBasis n k i),
          boundary y (certificateFibreBasis n k i)⟫_ℝ = 0
  bulk_remainder_orthogonal :
    ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
      ∀ i : Fin (Gegenbauer.fibreDimension n k),
        ⟪bulk x (certificateFibreBasis n k i),
          remainder y (certificateFibreBasis n k i)⟫_ℝ = 0
  boundary_remainder_orthogonal :
    ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
      ∀ i : Fin (Gegenbauer.fibreDimension n k),
        ⟪boundary x (certificateFibreBasis n k i),
          remainder y (certificateFibreBasis n k i)⟫_ℝ = 0

def assembleFiniteGramCertificate
    (n k L : ℕ) (hn : 3 ≤ n) (hkl : k ≤ L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (coordinates : HarmonicCoordinateData n k L
      (harmonicWeightedFibre n k L hn hkl degreeFibre)) :
    FiniteGramCertificate n k L where
  weights := harmonicPerronWeights n k L hn
  weights_unit := harmonicPerronWeights_unit n k L hn
  weights_eigenvector := harmonicPerronWeights_eigenvector n k L hn
  weights_nonneg := harmonicPerronWeights_nonneg n k L hn
  fibreAmplitudes := harmonicFibreAmplitudes n k L hn
  fibreAmplitudes_eq := harmonicFibreAmplitudes_apply n k L hn
  fibreAmplitudes_unit := harmonicFibreAmplitudes_unit n k L hn
  degreeFibre := degreeFibre
  degreeInjection := degreeBlockInclusion n k L hkl
  degree_orthogonal := degreeBlockInclusion_orthogonal n k L hkl
  fibre := harmonicWeightedFibre n k L hn hkl degreeFibre
  fibre_eq_weighted_degree :=
    harmonicWeightedFibre_apply n k L hn hkl degreeFibre
  coordinateDimension := coordinates.coordinateDimension
  lift := coordinates.lift
  bulk := coordinates.bulk
  boundary := coordinates.boundary
  remainder := coordinates.remainder
  spectralCoefficient := coordinates.spectralCoefficient
  spectralCoefficient_sq := coordinates.spectralCoefficient_sq
  decomposition := coordinates.decomposition
  lift_kernel := coordinates.lift_kernel
  bulk_kernel := coordinates.bulk_kernel
  bulk_boundary_orthogonal := coordinates.bulk_boundary_orthogonal
  bulk_remainder_orthogonal := coordinates.bulk_remainder_orthogonal
  boundary_remainder_orthogonal :=
    coordinates.boundary_remainder_orthogonal

end HarmonicCertificateAssembly

theorem solidHarmonicAxisLift_succ_apply
    (n k r : ℕ) (x : Euclidean n)
    (p : MvPolynomial (Fin n) ℝ) :
    solidHarmonicAxisLift n k x (r + 1) p =
      (MvPolynomial.C
        (2 * (r : ℝ) + harmonicAxisParameter n k - 2) *
          axisPolynomial n x) *
            solidHarmonicAxisLift n k x r p -
      (MvPolynomial.C
        ((r : ℝ) * ((r : ℝ) +
          harmonicAxisParameter n k - 3)) *
          radialPolynomial n) *
            solidHarmonicAxisLift n k x (r - 1) p := by
  cases r with
  | zero =>
      simp [solidHarmonicAxisLift_one_apply,
        solidHarmonicAxisLift_zero_apply]
  | succ r =>
      simpa only [Nat.cast_add, Nat.cast_one,
        Nat.add_sub_cancel] using
        solidHarmonicAxisLift_succ_succ_apply n k r x p

theorem solidHarmonicAxisLift_harmonic_and_directional
    {n k : ℕ} (x : Euclidean n) (hx : ‖x‖ = 1)
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ tangentHarmonicSubmodule n k x)
    (r : ℕ) :
    polynomialLaplacian n
        (solidHarmonicAxisLift n k x r p) = 0 ∧
      directionalDerivative n x
        (solidHarmonicAxisLift n k x r p) =
          MvPolynomial.C
            ((r : ℝ) * ((r : ℝ) +
              harmonicAxisParameter n k - 3)) *
            solidHarmonicAxisLift n k x (r - 1) p := by
  have hp' := (mem_tangentHarmonicSubmodule x p).mp hp
  induction r using Nat.twoStepInduction with
  | zero =>
      simpa using hp'.2
  | one =>
      constructor
      · rw [solidHarmonicAxisLift_one_apply, mul_assoc,
          polynomialLaplacian_C_mul,
          solidHarmonicAxis_polynomialLaplacian_axis_mul,
          hp'.2.1, hp'.2.2]
        simp
      · rw [solidHarmonicAxisLift_one_apply, mul_assoc,
          directionalDerivative_C_mul, directionalDerivative_mul,
          directionalDerivative_axisPolynomial_self x hx,
          hp'.2.2]
        simp only [one_mul, mul_zero, add_zero, Nat.cast_one,
          Nat.reduceSub, solidHarmonicAxisLift_zero_apply]
        have hcoefficient :
            harmonicAxisParameter n k - 2 =
              1 + harmonicAxisParameter n k - 3 := by
          ring
        rw [hcoefficient]
  | more r ihr ihrs =>
      rcases ihr with ⟨hlap_r, hder_r⟩
      rcases ihrs with ⟨hlap_rs, hder_rs⟩
      constructor
      · rw [solidHarmonicAxisLift_succ_succ_apply, map_sub,
          mul_assoc, polynomialLaplacian_C_mul,
          solidHarmonicAxis_polynomialLaplacian_axis_mul,
          hlap_rs, hder_rs, mul_assoc,
          polynomialLaplacian_C_mul,
          polynomialLaplacian_radial_mul
            (solidHarmonicAxisLift n k x r p)
            (solidHarmonicAxisLift_isHomogeneous x hp'.1 r),
          hlap_r]
        push_cast
        simp only [map_add, map_sub, map_mul, map_ofNat, map_one,
          mul_zero, add_zero]
        unfold harmonicAxisParameter
        simp only [map_add, map_mul, map_ofNat]
        ring
      · rw [solidHarmonicAxisLift_succ_succ_apply, map_sub,
          mul_assoc, directionalDerivative_C_mul,
          directionalDerivative_mul,
          directionalDerivative_axisPolynomial_self x hx,
          hder_rs, mul_assoc, directionalDerivative_C_mul,
          directionalDerivative_radial_mul, hder_r]
        have hrpred : r + 2 - 1 = r + 1 := by omega
        simp only [Nat.add_sub_cancel, hrpred]
        rw [solidHarmonicAxisLift_succ_apply n k r x p]
        push_cast
        simp only [map_add, map_sub, map_mul, map_ofNat, map_one]
        ring

theorem solidHarmonicAxisLift_mem_harmonic
    {n k : ℕ} (x : Euclidean n) (hx : ‖x‖ = 1)
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ tangentHarmonicSubmodule n k x)
    (r : ℕ) :
    solidHarmonicAxisLift n k x r p ∈
      harmonicHomogeneousSubmodule n (k + r) := by
  apply (mem_harmonicHomogeneousSubmodule _).mpr
  constructor
  · exact solidHarmonicAxisLift_isHomogeneous x
      ((mem_tangentHarmonicSubmodule x p).mp hp).1 r
  · simpa only [← polynomialLaplacian_apply] using
      (solidHarmonicAxisLift_harmonic_and_directional
        x hx hp r).1

def solidHarmonicAxisFischerScale (n k r : ℕ) : ℝ :=
  ∏ j ∈ Finset.range r,
    (2 * (j : ℝ) + harmonicAxisParameter n k - 2) *
      ((j : ℝ) + 1) *
      ((j : ℝ) + harmonicAxisParameter n k - 2)

@[simp] theorem solidHarmonicAxisFischerScale_zero (n k : ℕ) :
    solidHarmonicAxisFischerScale n k 0 = 1 := by
  simp [solidHarmonicAxisFischerScale]

theorem solidHarmonicAxisFischerScale_succ
    (n k r : ℕ) :
    solidHarmonicAxisFischerScale n k (r + 1) =
      solidHarmonicAxisFischerScale n k r *
        (2 * (r : ℝ) + harmonicAxisParameter n k - 2) *
        ((r : ℝ) + 1) *
        ((r : ℝ) + harmonicAxisParameter n k - 2) := by
  simp [solidHarmonicAxisFischerScale, Finset.prod_range_succ]
  ring

theorem solidHarmonicAxisFischerScale_pos
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ) :
    0 < solidHarmonicAxisFischerScale n k r := by
  unfold solidHarmonicAxisFischerScale
  apply Finset.prod_pos
  intro j hj
  have hnreal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hjreal : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hkreal : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hfirst :
      0 < 2 * (j : ℝ) + harmonicAxisParameter n k - 2 := by
    unfold harmonicAxisParameter
    linarith
  have hmiddle : 0 < (j : ℝ) + 1 := by positivity
  have hlast :
      0 < (j : ℝ) + harmonicAxisParameter n k - 2 := by
    unfold harmonicAxisParameter
    linarith
  exact mul_pos (mul_pos hfirst hmiddle) hlast

theorem fischer_polynomialInner_constant_mul_left
    (n : ℕ) (c : ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    Fischer.polynomialInner n (MvPolynomial.C c * p) q =
      c * Fischer.polynomialInner n p q := by
  rw [MvPolynomial.C_mul', Fischer.polynomialInner_smul_left]

theorem fischer_polynomialInner_constant_mul_right
    (n : ℕ) (c : ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    Fischer.polynomialInner n p (MvPolynomial.C c * q) =
      c * Fischer.polynomialInner n p q := by
  rw [MvPolynomial.C_mul', Fischer.polynomialInner_smul_right]

theorem solidHarmonicAxisLift_fischer_inner_succ
    {n k : ℕ} (x : Euclidean n) (hx : ‖x‖ = 1)
    (p q : tangentHarmonicSubmodule n k x) (r : ℕ) :
    Fischer.polynomialInner n
        (solidHarmonicAxisLift n k x (r + 1)
          (p : MvPolynomial (Fin n) ℝ))
        (solidHarmonicAxisLift n k x (r + 1)
          (q : MvPolynomial (Fin n) ℝ)) =
      (2 * (r : ℝ) + harmonicAxisParameter n k - 2) *
        ((r : ℝ) + 1) *
        ((r : ℝ) + harmonicAxisParameter n k - 2) *
        Fischer.polynomialInner n
          (solidHarmonicAxisLift n k x r
            (p : MvPolynomial (Fin n) ℝ))
          (solidHarmonicAxisLift n k x r
            (q : MvPolynomial (Fin n) ℝ)) := by
  have hqmem := solidHarmonicAxisLift_mem_harmonic
    x hx q.property (r + 1)
  let qnext : harmonicHomogeneousSubmodule n (k + (r + 1)) :=
    ⟨solidHarmonicAxisLift n k x (r + 1)
      (q : MvPolynomial (Fin n) ℝ), hqmem⟩
  have hrad :
      Fischer.polynomialInner n
        (radialPolynomial n *
          solidHarmonicAxisLift n k x (r - 1)
            (p : MvPolynomial (Fin n) ℝ))
        (solidHarmonicAxisLift n k x (r + 1)
          (q : MvPolynomial (Fin n) ℝ)) = 0 :=
    fischer_polynomialInner_radial_harmonic
      (solidHarmonicAxisLift n k x (r - 1)
        (p : MvPolynomial (Fin n) ℝ)) qnext
  have hder :=
    (solidHarmonicAxisLift_harmonic_and_directional
      x hx q.property (r + 1)).2
  calc
    Fischer.polynomialInner n
        (solidHarmonicAxisLift n k x (r + 1)
          (p : MvPolynomial (Fin n) ℝ))
        (solidHarmonicAxisLift n k x (r + 1)
          (q : MvPolynomial (Fin n) ℝ)) =
      (2 * (r : ℝ) + harmonicAxisParameter n k - 2) *
          Fischer.polynomialInner n
            (axisPolynomial n x *
              solidHarmonicAxisLift n k x r
                (p : MvPolynomial (Fin n) ℝ))
            (solidHarmonicAxisLift n k x (r + 1)
              (q : MvPolynomial (Fin n) ℝ)) -
        ((r : ℝ) * ((r : ℝ) +
          harmonicAxisParameter n k - 3)) *
          Fischer.polynomialInner n
            (radialPolynomial n *
              solidHarmonicAxisLift n k x (r - 1)
                (p : MvPolynomial (Fin n) ℝ))
            (solidHarmonicAxisLift n k x (r + 1)
              (q : MvPolynomial (Fin n) ℝ)) := by
        rw [solidHarmonicAxisLift_succ_apply,
          fischer_polynomialInner_sub_left,
          mul_assoc, fischer_polynomialInner_constant_mul_left,
          mul_assoc, fischer_polynomialInner_constant_mul_left]
    _ =
      (2 * (r : ℝ) + harmonicAxisParameter n k - 2) *
        Fischer.polynomialInner n
          (solidHarmonicAxisLift n k x r
            (p : MvPolynomial (Fin n) ℝ))
          (directionalDerivative n x
            (solidHarmonicAxisLift n k x (r + 1)
              (q : MvPolynomial (Fin n) ℝ))) := by
        rw [hrad, mul_zero, sub_zero,
          Fischer.polynomialInner_axis_directional]
    _ = _ := by
        rw [hder, fischer_polynomialInner_constant_mul_right]
        push_cast
        ring

theorem solidHarmonicAxisLift_fischer_inner
    {n k : ℕ} (x : Euclidean n) (hx : ‖x‖ = 1)
    (p q : tangentHarmonicSubmodule n k x) (r : ℕ) :
    Fischer.polynomialInner n
        (solidHarmonicAxisLift n k x r
          (p : MvPolynomial (Fin n) ℝ))
        (solidHarmonicAxisLift n k x r
          (q : MvPolynomial (Fin n) ℝ)) =
      solidHarmonicAxisFischerScale n k r *
        Fischer.polynomialInner n
          (p : MvPolynomial (Fin n) ℝ)
          (q : MvPolynomial (Fin n) ℝ) := by
  induction r with
  | zero =>
      simp
  | succ r ihr =>
      rw [solidHarmonicAxisLift_fischer_inner_succ x hx p q r,
        ihr, solidHarmonicAxisFischerScale_succ]
      ring

def solidHarmonicAxisPolynomialLift
    {n : ℕ} (k r : ℕ) (x : Euclidean n) (hx : ‖x‖ = 1) :
    tangentHarmonicSubmodule n k x →ₗ[ℝ]
      harmonicHomogeneousSubmodule n (k + r) :=
  (solidHarmonicAxisLift n k x r).restrict
    (fun _ hp => solidHarmonicAxisLift_mem_harmonic
      x hx hp r)

def solidHarmonicAxisPolynomialIsometry
    {n : ℕ} (hn : 3 ≤ n) (k r : ℕ)
    (x : Euclidean n) (hx : ‖x‖ = 1) :
    tangentHarmonicSubmodule n k x →ₗᵢ[ℝ]
      harmonicHomogeneousSubmodule n (k + r) := by
  let scale := solidHarmonicAxisFischerScale n k r
  have hscale : 0 < scale :=
    solidHarmonicAxisFischerScale_pos hn k r
  let lift :
      tangentHarmonicSubmodule n k x →ₗ[ℝ]
        harmonicHomogeneousSubmodule n (k + r) :=
    (Real.sqrt scale)⁻¹ • solidHarmonicAxisPolynomialLift k r x hx
  refine lift.isometryOfInner ?_
  intro p q
  have hsqrt : 0 < Real.sqrt scale := Real.sqrt_pos.mpr hscale
  have hsquare : Real.sqrt scale ^ 2 = scale :=
    Real.sq_sqrt hscale.le
  change
    ⟪(Real.sqrt scale)⁻¹ •
        solidHarmonicAxisPolynomialLift k r x hx p,
      (Real.sqrt scale)⁻¹ •
        solidHarmonicAxisPolynomialLift k r x hx q⟫_ℝ =
      ⟪p, q⟫_ℝ
  rw [Fischer.harmonic_inner_eq,
    Fischer.harmonicInner_eq_polynomialInner,
    Fischer.tangent_inner_eq,
    Fischer.tangentInner_eq_polynomialInner]
  change
    Fischer.polynomialInner n
        ((Real.sqrt scale)⁻¹ •
          solidHarmonicAxisLift n k x r
            (p : MvPolynomial (Fin n) ℝ))
        ((Real.sqrt scale)⁻¹ •
          solidHarmonicAxisLift n k x r
            (q : MvPolynomial (Fin n) ℝ)) =
      Fischer.polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ)
  rw [Fischer.polynomialInner_smul_left,
    Fischer.polynomialInner_smul_right,
    solidHarmonicAxisLift_fischer_inner x hx p q r]
  change
    (Real.sqrt scale)⁻¹ *
      ((Real.sqrt scale)⁻¹ *
        (scale * Fischer.polynomialInner n
          (p : MvPolynomial (Fin n) ℝ)
          (q : MvPolynomial (Fin n) ℝ))) =
      Fischer.polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ)
  field_simp [ne_of_gt hsqrt]
  rw [hsquare]

def harmonicReferenceUnitAxis
    {n : ℕ} (hn : 0 < n) : Euclidean n :=
  EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)

@[simp] theorem harmonicReferenceUnitAxis_norm
    {n : ℕ} (hn : 0 < n) :
    ‖harmonicReferenceUnitAxis hn‖ = 1 := by
  simp [harmonicReferenceUnitAxis]

def unitHarmonicDegreeFibre
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (i : Jacobi.Index k L)
    (x : Euclidean n) (hx : ‖x‖ = 1) :
    CertificateFibre n k →ₗᵢ[ℝ]
      CertificateDegreeAmbient n k L i :=
  (HarmonicCertificateAssembly.harmonicDegreeEuclideanEquiv
    n k L (by omega) i).toLinearIsometry.comp
      ((solidHarmonicAxisPolynomialIsometry
        hn k i.val x hx).comp
          (HarmonicCertificateAssembly.tangentPolynomialEuclideanEquiv
            n k x (finrank_tangentHarmonicSubmodule
              hn k x hx)).symm.toLinearIsometry)

def harmonicDegreeFibre
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (i : Jacobi.Index k L) (x : Euclidean n) :
    CertificateFibre n k →ₗᵢ[ℝ]
      CertificateDegreeAmbient n k L i := by
  have hnpositive : 0 < n := by omega
  exact
    if hx : ‖x‖ = 1 then
      unitHarmonicDegreeFibre hn k L i x hx
    else
      unitHarmonicDegreeFibre hn k L i
        (harmonicReferenceUnitAxis hnpositive)
        (harmonicReferenceUnitAxis_norm hnpositive)

@[simp] theorem harmonicDegreeFibre_of_unit
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (i : Jacobi.Index k L)
    (x : Euclidean n) (hx : ‖x‖ = 1) :
    harmonicDegreeFibre hn k L i x =
      unitHarmonicDegreeFibre hn k L i x hx := by
  simp [harmonicDegreeFibre, hx]

end

end SpherePacking
