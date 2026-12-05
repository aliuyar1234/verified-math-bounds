import Dobrowolski.Spherical.Upstream.Weights

/-!
Finite spherical-code estimates adapted from OpenAI's ten-proofs, MetricCodes.lean.
Revision 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6. Distributed under the Apache
License, Version 2.0. See the accompanying LICENSE file.
-/

namespace SpherePacking

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HarmonicCoordinateChannels

abbrev MatrixCoordinateIndex (n k L : ℕ) :=
  Σ _ : Fin (truncatedHarmonicDimension n k L),
    Fin (truncatedHarmonicDimension n k L)

abbrev ProjectionMatrixSpace (n k L : ℕ) :=
  PiLp 2 (fun _ : Fin (truncatedHarmonicDimension n k L) =>
    CertificateAmbient n k L)

abbrev HarmonicRowChannelSpace (n k L : ℕ) :=
  PiLp 2 (fun _ : Fin n => CertificateAmbient n k L)

abbrev HarmonicDegreeRowChannelSpace
    (n k L : ℕ) (i : Jacobi.Index k L) :=
  PiLp 2 (fun _ : Fin n => CertificateDegreeAmbient n k L i)

theorem sourceChannelCoefficient_nonneg
    {n k L : ℕ} (hn : 3 ≤ n)
    (m i : Jacobi.Index k L) :
    0 ≤ SourceJacobiWeights.sourceChannelCoefficient n k L m i := by
  have hdimension :
      0 < Real.sqrt
        (Gegenbauer.harmonicDimension n (k + i.val) : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Gegenbauer.harmonicDimension_pos
      (by omega : 2 ≤ n) (k + i.val)
  have hmatrix :
      0 ≤ Gegenbauer.jacobiMatrix n k L m i := by
    simpa [Jacobi.matrix] using
      Perron.matrix_entry_nonneg hn k L m i
  have hsource :=
    SourceJacobiWeights.jacobiMatrix_mul_sqrt_harmonicDimension
      hn m i
  have hproduct :
      0 ≤ SourceJacobiWeights.sourceChannelCoefficient n k L m i *
        Real.sqrt
          (Gegenbauer.harmonicDimension n (k + i.val) : ℝ) := by
    rw [← hsource]
    exact mul_nonneg hmatrix (Real.sqrt_nonneg _)
  nlinarith

def sourceAdjacentBlockCoefficient
    (n k L : ℕ) (hn : 3 ≤ n)
    (target source : Jacobi.Index k L) : ℝ :=
  Real.sqrt
    (SourceJacobiWeights.sourceChannelCoefficient n k L source target *
      HarmonicCertificateAssembly.harmonicRecurrenceWeight
        n k L hn target /
      (Jacobi.topEigenvalue n k L *
        HarmonicCertificateAssembly.harmonicRecurrenceWeight
          n k L hn source))

theorem sourceAdjacentBlockCoefficient_sq
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L)
    (target source : Jacobi.Index k L) :
    sourceAdjacentBlockCoefficient n k L hn target source ^ 2 =
      SourceJacobiWeights.sourceChannelCoefficient
        n k L source target *
        HarmonicCertificateAssembly.harmonicRecurrenceWeight
          n k L hn target /
      (Jacobi.topEigenvalue n k L *
        HarmonicCertificateAssembly.harmonicRecurrenceWeight
          n k L hn source) := by
  unfold sourceAdjacentBlockCoefficient
  apply Real.sq_sqrt
  exact div_nonneg
    (mul_nonneg (sourceChannelCoefficient_nonneg hn source target)
      (HarmonicPerronPositivity.harmonicRecurrenceWeight_pos
        n k L hn target).le)
    (mul_pos
      (HarmonicPerronPositivity.topEigenvalue_pos_of_lt hn hkl)
      (HarmonicPerronPositivity.harmonicRecurrenceWeight_pos
        n k L hn source)).le

theorem sourceAdjacentBlockCoefficient_sq_sum
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L)
    (source : Jacobi.Index k L) :
    (∑ target : Jacobi.Index k L,
      sourceAdjacentBlockCoefficient n k L hn target source ^ 2) = 1 := by
  classical
  simp_rw [sourceAdjacentBlockCoefficient_sq hn hkl]
  rw [← Finset.sum_div]
  have hrecurrence :=
    SourceJacobiWeights.finiteGramRecurrenceWeight_eigenrecurrence
      hn (HarmonicCertificateAssembly.harmonicPerronWeights
        n k L hn)
      (Jacobi.topEigenvalue n k L)
      (HarmonicCertificateAssembly.harmonicPerronWeights_eigenvector
        n k L hn) source
  change
    (∑ target : Jacobi.Index k L,
      SourceJacobiWeights.sourceChannelCoefficient
        n k L source target *
        HarmonicCertificateAssembly.harmonicRecurrenceWeight
          n k L hn target) =
      Jacobi.topEigenvalue n k L *
        HarmonicCertificateAssembly.harmonicRecurrenceWeight
          n k L hn source at hrecurrence
  rw [hrecurrence]
  exact div_self
    (mul_pos
      (HarmonicPerronPositivity.topEigenvalue_pos_of_lt hn hkl)
      (HarmonicPerronPositivity.harmonicRecurrenceWeight_pos
        n k L hn source)).ne'

theorem sourceAdjacentBlockCoefficient_amplitude_identity
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L)
    (target source : Jacobi.Index k L) :
    sourceAdjacentBlockCoefficient n k L hn target source *
        HarmonicCertificateAssembly.harmonicFibreAmplitudes
          n k L hn target *
        Real.sqrt
          (SourceJacobiWeights.sourceChannelCoefficient
            n k L source target) =
      sourceAdjacentBlockCoefficient n k L hn target source ^ 2 *
        Real.sqrt (Jacobi.topEigenvalue n k L) *
        HarmonicCertificateAssembly.harmonicFibreAmplitudes
          n k L hn source := by
  have hcoefficient := sourceChannelCoefficient_nonneg
    hn source target
  have heigen :=
    HarmonicPerronPositivity.topEigenvalue_pos_of_lt hn hkl
  have hsource :=
    HarmonicPerronPositivity.harmonicRecurrenceWeight_pos
      n k L hn source
  have hnormal :=
    HarmonicCertificateAssembly.harmonicRecurrenceNormalization_pos
      n k L hn
  have hleft :
      0 ≤ sourceAdjacentBlockCoefficient n k L hn target source *
        HarmonicCertificateAssembly.harmonicFibreAmplitudes
          n k L hn target *
        Real.sqrt
          (SourceJacobiWeights.sourceChannelCoefficient
            n k L source target) := by
    exact mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _)
        (HarmonicPerronPositivity.harmonicFibreAmplitudes_pos
          n k L hn target).le)
      (Real.sqrt_nonneg _)
  have hright :
      0 ≤ sourceAdjacentBlockCoefficient n k L hn target source ^ 2 *
        Real.sqrt (Jacobi.topEigenvalue n k L) *
        HarmonicCertificateAssembly.harmonicFibreAmplitudes
          n k L hn source := by
    exact mul_nonneg
      (mul_nonneg (sq_nonneg _)
        (Real.sqrt_nonneg _))
      (HarmonicPerronPositivity.harmonicFibreAmplitudes_pos
        n k L hn source).le
  have hsquare :
      (sourceAdjacentBlockCoefficient n k L hn target source *
        HarmonicCertificateAssembly.harmonicFibreAmplitudes
          n k L hn target *
        Real.sqrt
          (SourceJacobiWeights.sourceChannelCoefficient
            n k L source target)) ^ 2 =
      (sourceAdjacentBlockCoefficient n k L hn target source ^ 2 *
        Real.sqrt (Jacobi.topEigenvalue n k L) *
        HarmonicCertificateAssembly.harmonicFibreAmplitudes
          n k L hn source) ^ 2 := by
    simp only [mul_pow]
    rw [sourceAdjacentBlockCoefficient_sq hn hkl target source,
      HarmonicCertificateAssembly.harmonicFibreAmplitudes_sq
        n k L hn target,
      Real.sq_sqrt hcoefficient,
      Real.sq_sqrt heigen.le,
      HarmonicCertificateAssembly.harmonicFibreAmplitudes_sq
        n k L hn source]
    field_simp [heigen.ne', hsource.ne', hnormal.ne']
  nlinarith

theorem sourceAdjacentBlockCoefficient_amplitude_sum
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L)
    (source : Jacobi.Index k L) :
    (∑ target : Jacobi.Index k L,
      sourceAdjacentBlockCoefficient n k L hn target source *
        HarmonicCertificateAssembly.harmonicFibreAmplitudes
          n k L hn target *
        Real.sqrt
          (SourceJacobiWeights.sourceChannelCoefficient
            n k L source target)) =
      Real.sqrt (Jacobi.topEigenvalue n k L) *
        HarmonicCertificateAssembly.harmonicFibreAmplitudes
          n k L hn source := by
  simp_rw [sourceAdjacentBlockCoefficient_amplitude_identity
    hn hkl]
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    sourceAdjacentBlockCoefficient_sq_sum hn hkl]
  simp

def harmonicDegreeBlockEquiv
    (n k L : ℕ) (hkl : k ≤ L) :
    HarmonicCertificateAssembly.DegreeBlockPi n k L ≃ₗᵢ[ℝ]
      CertificateAmbient n k L :=
  (HarmonicCertificateAssembly.degreeBlockFlatten n k L).trans
    (HarmonicCertificateAssembly.degreeBlockReindex n k L hkl)

def harmonicDegreeAxisTensor
    (n k L : ℕ) (i : Jacobi.Index k L)
    (x : Euclidean n) :
    CertificateDegreeAmbient n k L i →ₗ[ℝ]
      HarmonicDegreeRowChannelSpace n k L i where
  toFun u := WithLp.toLp 2 (fun a : Fin n => x a • u)
  map_add' u v := by
    apply PiLp.ext
    intro a
    exact smul_add (x a) u v
  map_smul' c u := by
    apply PiLp.ext
    intro a
    exact smul_comm (x a) c u

structure SourceAdjacentChannelData
    (n k L : ℕ)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i) where
  channel : (target source : Jacobi.Index k L) →
    CertificateDegreeAmbient n k L source →ₗ[ℝ]
      HarmonicDegreeRowChannelSpace n k L target
  channel_inner :
    ∀ (target source : Jacobi.Index k L),
      SourceJacobiWeights.sourceChannelCoefficient
        n k L source target ≠ 0 →
      ∀ u v : CertificateDegreeAmbient n k L source,
        ⟪channel target source u,
          channel target source v⟫_ℝ = ⟪u, v⟫_ℝ
  channel_zero :
    ∀ (target source : Jacobi.Index k L),
      SourceJacobiWeights.sourceChannelCoefficient
        n k L source target = 0 →
      channel target source = 0
  channel_orthogonal :
    ∀ (target source₁ source₂ : Jacobi.Index k L),
      source₁ ≠ source₂ →
      ∀ (u : CertificateDegreeAmbient n k L source₁)
        (v : CertificateDegreeAmbient n k L source₂),
        ⟪channel target source₁ u,
          channel target source₂ v⟫_ℝ = 0
  axis_projection :
    ∀ x ∈ unitSphere n,
      ∀ (target source : Jacobi.Index k L)
        (u : CertificateFibre n k),
        (channel target source).adjoint
          (harmonicDegreeAxisTensor n k L target x
            (degreeFibre target x u)) =
          Real.sqrt
              (SourceJacobiWeights.sourceChannelCoefficient
                n k L source target) •
            degreeFibre source x u

abbrev SourceTargetRowSpace (n k L : ℕ) :=
  PiLp 2 (fun target : Jacobi.Index k L =>
    HarmonicDegreeRowChannelSpace n k L target)

def sourceAdjacentTargetLinearMap
    {n k L : ℕ} (hn : 3 ≤ n)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (adjacent : SourceAdjacentChannelData n k L degreeFibre) :
    HarmonicCertificateAssembly.DegreeBlockPi n k L →ₗ[ℝ]
      SourceTargetRowSpace n k L where
  toFun v := WithLp.toLp 2
    (fun target : Jacobi.Index k L =>
      ∑ source : Jacobi.Index k L,
        sourceAdjacentBlockCoefficient n k L hn target source •
          adjacent.channel target source (v source))
  map_add' u v := by
    apply PiLp.ext
    intro target
    change
      (∑ source : Jacobi.Index k L,
        sourceAdjacentBlockCoefficient n k L hn target source •
          adjacent.channel target source
            (u source + v source)) =
        (∑ source : Jacobi.Index k L,
          sourceAdjacentBlockCoefficient n k L hn target source •
            adjacent.channel target source (u source)) +
        (∑ source : Jacobi.Index k L,
          sourceAdjacentBlockCoefficient n k L hn target source •
            adjacent.channel target source (v source))
    simp_rw [map_add, smul_add]
    rw [Finset.sum_add_distrib]
  map_smul' c u := by
    apply PiLp.ext
    intro target
    change
      (∑ source : Jacobi.Index k L,
        sourceAdjacentBlockCoefficient n k L hn target source •
          adjacent.channel target source (c • u source)) =
        c •
          (∑ source : Jacobi.Index k L,
            sourceAdjacentBlockCoefficient n k L hn target source •
              adjacent.channel target source (u source))
    simp_rw [map_smul]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro source hsource
    exact smul_comm _ _ _

theorem sourceAdjacentTargetLinearMap_inner
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (adjacent : SourceAdjacentChannelData n k L degreeFibre)
    (u v : HarmonicCertificateAssembly.DegreeBlockPi n k L) :
    ⟪sourceAdjacentTargetLinearMap hn degreeFibre adjacent u,
      sourceAdjacentTargetLinearMap hn degreeFibre adjacent v⟫_ℝ =
      ⟪u, v⟫_ℝ := by
  classical
  rw [PiLp.inner_apply]
  change
    (∑ target : Jacobi.Index k L,
      ⟪∑ source : Jacobi.Index k L,
          sourceAdjacentBlockCoefficient n k L hn target source •
            adjacent.channel target source (u source),
        ∑ source : Jacobi.Index k L,
          sourceAdjacentBlockCoefficient n k L hn target source •
            adjacent.channel target source (v source)⟫_ℝ) =
      ⟪u, v⟫_ℝ
  simp_rw [sum_inner, inner_sum]
  calc
    (∑ target : Jacobi.Index k L,
      ∑ source : Jacobi.Index k L,
        ∑ other : Jacobi.Index k L,
          ⟪sourceAdjacentBlockCoefficient
              n k L hn target source •
                adjacent.channel target source (u source),
            sourceAdjacentBlockCoefficient
              n k L hn target other •
                adjacent.channel target other (v other)⟫_ℝ) =
      ∑ target : Jacobi.Index k L,
        ∑ source : Jacobi.Index k L,
          sourceAdjacentBlockCoefficient
              n k L hn target source ^ 2 *
            ⟪u source, v source⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro target htarget
      apply Finset.sum_congr rfl
      intro source hsource
      rw [Finset.sum_eq_single source]
      · by_cases hzero :
          SourceJacobiWeights.sourceChannelCoefficient
            n k L source target = 0
        · rw [adjacent.channel_zero target source hzero]
          simp
          have hcoefficient :
              sourceAdjacentBlockCoefficient
                n k L hn target source = 0 := by
            simp [sourceAdjacentBlockCoefficient, hzero]
          simp [hcoefficient]
        · rw [real_inner_smul_left, real_inner_smul_right,
            adjacent.channel_inner target source hzero]
          ring
      · intro other hother hne
        rw [real_inner_smul_left, real_inner_smul_right,
          adjacent.channel_orthogonal target source other hne.symm]
        ring
      · simp
    _ = ∑ source : Jacobi.Index k L,
          (∑ target : Jacobi.Index k L,
            sourceAdjacentBlockCoefficient
              n k L hn target source ^ 2) *
              ⟪u source, v source⟫_ℝ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro source hsource
      rw [Finset.sum_mul]
    _ = ⟪u, v⟫_ℝ := by
      simp_rw [sourceAdjacentBlockCoefficient_sq_sum hn hkl,
        one_mul]
      rw [PiLp.inner_apply]

def sourceAdjacentTargetIsometry
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (adjacent : SourceAdjacentChannelData n k L degreeFibre) :
    HarmonicCertificateAssembly.DegreeBlockPi n k L →ₗᵢ[ℝ]
      SourceTargetRowSpace n k L :=
  (sourceAdjacentTargetLinearMap hn degreeFibre adjacent).isometryOfInner
    (sourceAdjacentTargetLinearMap_inner hn hkl degreeFibre adjacent)

def sourceTargetRowTransportLinearMap
    (n k L : ℕ) (hkl : k ≤ L) :
    SourceTargetRowSpace n k L →ₗ[ℝ]
      HarmonicRowChannelSpace n k L where
  toFun v := WithLp.toLp 2
    (fun a : Fin n =>
      harmonicDegreeBlockEquiv n k L hkl
        (WithLp.toLp 2
          (fun target : Jacobi.Index k L => v target a)))
  map_add' u v := by
    apply PiLp.ext
    intro a
    change
      harmonicDegreeBlockEquiv n k L hkl
          (WithLp.toLp 2
            (fun target : Jacobi.Index k L =>
              u target a + v target a)) =
        harmonicDegreeBlockEquiv n k L hkl
            (WithLp.toLp 2
              (fun target : Jacobi.Index k L => u target a)) +
          harmonicDegreeBlockEquiv n k L hkl
            (WithLp.toLp 2
              (fun target : Jacobi.Index k L => v target a))
    rw [← map_add]
    congr 1
  map_smul' c v := by
    apply PiLp.ext
    intro a
    change
      harmonicDegreeBlockEquiv n k L hkl
          (WithLp.toLp 2
            (fun target : Jacobi.Index k L =>
              c • v target a)) =
        c • harmonicDegreeBlockEquiv n k L hkl
          (WithLp.toLp 2
            (fun target : Jacobi.Index k L => v target a))
    rw [← map_smul]
    congr 1

theorem sourceTargetRowTransportLinearMap_inner
    (n k L : ℕ) (hkl : k ≤ L)
    (u v : SourceTargetRowSpace n k L) :
    ⟪sourceTargetRowTransportLinearMap n k L hkl u,
      sourceTargetRowTransportLinearMap n k L hkl v⟫_ℝ =
      ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply]
  calc
    (∑ a : Fin n,
      ⟪harmonicDegreeBlockEquiv n k L hkl
          (WithLp.toLp 2
            (fun target : Jacobi.Index k L => u target a)),
        harmonicDegreeBlockEquiv n k L hkl
          (WithLp.toLp 2
            (fun target : Jacobi.Index k L => v target a))⟫_ℝ) =
      ∑ a : Fin n,
        ∑ target : Jacobi.Index k L,
          ⟪u target a, v target a⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(harmonicDegreeBlockEquiv n k L hkl).inner_map_map,
        PiLp.inner_apply]
    _ = ∑ target : Jacobi.Index k L,
          ∑ a : Fin n, ⟪u target a, v target a⟫_ℝ := by
      rw [Finset.sum_comm]
    _ = ⟪u, v⟫_ℝ := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro target htarget
      rw [PiLp.inner_apply]

def sourceTargetRowTransport
    (n k L : ℕ) (hkl : k ≤ L) :
    SourceTargetRowSpace n k L →ₗᵢ[ℝ]
      HarmonicRowChannelSpace n k L :=
  (sourceTargetRowTransportLinearMap n k L hkl).isometryOfInner
    (sourceTargetRowTransportLinearMap_inner n k L hkl)

def sourceAdjacentHarmonicRow
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (adjacent : SourceAdjacentChannelData n k L degreeFibre) :
    CertificateAmbient n k L →ₗᵢ[ℝ]
      HarmonicRowChannelSpace n k L :=
  (sourceTargetRowTransport n k L (Nat.le_of_lt hkl)).comp
    ((sourceAdjacentTargetIsometry hn hkl degreeFibre adjacent).comp
      (harmonicDegreeBlockEquiv n k L
        (Nat.le_of_lt hkl)).symm.toLinearIsometry)

abbrev ProjectionChannelSpace (n k L : ℕ) :=
  PiLp 2 (fun _ : Fin (n + 1) => ProjectionMatrixSpace n k L)

def harmonicAxisTensor
    (n k L : ℕ) (x : Euclidean n) :
    CertificateAmbient n k L →ₗ[ℝ]
      HarmonicRowChannelSpace n k L where
  toFun u := WithLp.toLp 2
    (fun a : Fin n => x a • u)
  map_add' u v := by
    apply PiLp.ext
    intro a
    simp [smul_add]
  map_smul' c u := by
    apply PiLp.ext
    intro a
    change x a • (c • u) = c • (x a • u)
    exact smul_comm _ _ _

@[simp] theorem harmonicDegreeBlockEquiv_symm_degreeBlockInclusion
    (n k L : ℕ) (hkl : k ≤ L)
    (i : Jacobi.Index k L)
    (u : CertificateDegreeAmbient n k L i) :
    (harmonicDegreeBlockEquiv n k L hkl).symm
        (HarmonicCertificateAssembly.degreeBlockInclusion
          n k L hkl i u) =
      PiLp.single 2 i u := by
  change
    (harmonicDegreeBlockEquiv n k L hkl).symm
        (harmonicDegreeBlockEquiv n k L hkl
          (PiLp.single 2 i u)) = PiLp.single 2 i u
  exact (harmonicDegreeBlockEquiv n k L hkl).symm_apply_apply _

theorem harmonicDegreeBlockEquiv_symm_weightedFibre
    (n k L : ℕ) (hn : 3 ≤ n) (hkl : k ≤ L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (x : Euclidean n) (u : CertificateFibre n k)
    (i : Jacobi.Index k L) :
    ((harmonicDegreeBlockEquiv n k L hkl).symm
      (HarmonicCertificateAssembly.harmonicWeightedFibre
        n k L hn hkl degreeFibre x u)) i =
      HarmonicCertificateAssembly.harmonicFibreAmplitudes
        n k L hn i • degreeFibre i x u := by
  classical
  rw [HarmonicCertificateAssembly.harmonicWeightedFibre_apply,
    map_sum]
  simp only [map_smul,
    harmonicDegreeBlockEquiv_symm_degreeBlockInclusion]
  change
    ((∑ j : Jacobi.Index k L,
      HarmonicCertificateAssembly.harmonicFibreAmplitudes
          n k L hn j •
        PiLp.single 2 j (degreeFibre j x u)).ofLp) i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

theorem sourceTargetRowTransport_inner_axisTensor
    (n k L : ℕ) (hkl : k ≤ L)
    (v : SourceTargetRowSpace n k L)
    (x : Euclidean n) (z : CertificateAmbient n k L) :
    ⟪sourceTargetRowTransport n k L hkl v,
      harmonicAxisTensor n k L x z⟫_ℝ =
      ∑ target : Jacobi.Index k L,
        ⟪v target,
          harmonicDegreeAxisTensor n k L target x
            ((harmonicDegreeBlockEquiv n k L hkl).symm z
              target)⟫_ℝ := by
  classical
  rw [PiLp.inner_apply]
  calc
    (∑ a : Fin n,
      ⟪harmonicDegreeBlockEquiv n k L hkl
          (WithLp.toLp 2
            (fun target : Jacobi.Index k L => v target a)),
        x a • z⟫_ℝ) =
      ∑ a : Fin n,
        ∑ target : Jacobi.Index k L,
          ⟪v target a,
            x a •
              ((harmonicDegreeBlockEquiv n k L hkl).symm z
                target)⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← (harmonicDegreeBlockEquiv n k L hkl).apply_symm_apply
        (x a • z),
        (harmonicDegreeBlockEquiv n k L hkl).inner_map_map,
        map_smul, PiLp.inner_apply]
      rfl
    _ = ∑ target : Jacobi.Index k L,
          ∑ a : Fin n,
            ⟪v target a,
              x a •
                ((harmonicDegreeBlockEquiv n k L hkl).symm z
                  target)⟫_ℝ := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro target htarget
      rw [PiLp.inner_apply]
      rfl

theorem sourceAdjacentChannel_inner_degreeAxisTensor
    {n k L : ℕ}
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (adjacent : SourceAdjacentChannelData n k L degreeFibre)
    (x : Euclidean n) (hx : x ∈ unitSphere n)
    (target source : Jacobi.Index k L)
    (z : CertificateDegreeAmbient n k L source)
    (u : CertificateFibre n k) (a : ℝ) :
    ⟪adjacent.channel target source z,
      harmonicDegreeAxisTensor n k L target x
        (a • degreeFibre target x u)⟫_ℝ =
      a *
        Real.sqrt
          (SourceJacobiWeights.sourceChannelCoefficient
            n k L source target) *
        ⟪z, degreeFibre source x u⟫_ℝ := by
  rw [map_smul, real_inner_smul_right,
    ← LinearMap.adjoint_inner_right
      (adjacent.channel target source) z
      (harmonicDegreeAxisTensor n k L target x
        (degreeFibre target x u)),
    adjacent.axis_projection x hx target source u,
    real_inner_smul_right]
  ring

theorem harmonicWeightedFibre_ambient_inner
    (n k L : ℕ) (hn : 3 ≤ n) (hkl : k ≤ L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (x : Euclidean n) (u : CertificateFibre n k)
    (z : CertificateAmbient n k L) :
    ⟪z, HarmonicCertificateAssembly.harmonicWeightedFibre
      n k L hn hkl degreeFibre x u⟫_ℝ =
      ∑ source : Jacobi.Index k L,
        HarmonicCertificateAssembly.harmonicFibreAmplitudes
          n k L hn source *
          ⟪(harmonicDegreeBlockEquiv n k L hkl).symm z source,
            degreeFibre source x u⟫_ℝ := by
  rw [← (harmonicDegreeBlockEquiv n k L hkl).symm.inner_map_map,
    PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro source hsource
  rw [harmonicDegreeBlockEquiv_symm_weightedFibre,
    real_inner_smul_right]

theorem sourceAdjacentHarmonicRow_inner_axis_fibre
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (adjacent : SourceAdjacentChannelData n k L degreeFibre)
    (x : Euclidean n) (hx : x ∈ unitSphere n)
    (u : CertificateFibre n k)
    (z : CertificateAmbient n k L) :
    ⟪sourceAdjacentHarmonicRow hn hkl degreeFibre adjacent z,
      harmonicAxisTensor n k L x
        (HarmonicCertificateAssembly.harmonicWeightedFibre
          n k L hn (Nat.le_of_lt hkl) degreeFibre x u)⟫_ℝ =
      Real.sqrt (Jacobi.topEigenvalue n k L) *
        ⟪z, HarmonicCertificateAssembly.harmonicWeightedFibre
          n k L hn (Nat.le_of_lt hkl) degreeFibre x u⟫_ℝ := by
  classical
  let hweak : k ≤ L := Nat.le_of_lt hkl
  let block : HarmonicCertificateAssembly.DegreeBlockPi n k L :=
    (harmonicDegreeBlockEquiv n k L hweak).symm z
  change
    ⟪sourceTargetRowTransport n k L hweak
        (sourceAdjacentTargetLinearMap
          hn degreeFibre adjacent block),
      harmonicAxisTensor n k L x
        (HarmonicCertificateAssembly.harmonicWeightedFibre
          n k L hn hweak degreeFibre x u)⟫_ℝ = _
  rw [sourceTargetRowTransport_inner_axisTensor]
  simp_rw [harmonicDegreeBlockEquiv_symm_weightedFibre]
  calc
    (∑ target : Jacobi.Index k L,
      ⟪sourceAdjacentTargetLinearMap
          hn degreeFibre adjacent block target,
        harmonicDegreeAxisTensor n k L target x
          (HarmonicCertificateAssembly.harmonicFibreAmplitudes
            n k L hn target • degreeFibre target x u)⟫_ℝ) =
      ∑ target : Jacobi.Index k L,
        ∑ source : Jacobi.Index k L,
          (sourceAdjacentBlockCoefficient n k L hn target source *
            HarmonicCertificateAssembly.harmonicFibreAmplitudes
              n k L hn target *
            Real.sqrt
              (SourceJacobiWeights.sourceChannelCoefficient
                n k L source target)) *
            ⟪block source, degreeFibre source x u⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro target htarget
      change
        ⟪∑ source : Jacobi.Index k L,
            sourceAdjacentBlockCoefficient n k L hn target source •
              adjacent.channel target source (block source),
          harmonicDegreeAxisTensor n k L target x
            (HarmonicCertificateAssembly.harmonicFibreAmplitudes
              n k L hn target • degreeFibre target x u)⟫_ℝ = _
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro source hsource
      rw [real_inner_smul_left,
        sourceAdjacentChannel_inner_degreeAxisTensor
          degreeFibre adjacent x hx target source
          (block source) u
          (HarmonicCertificateAssembly.harmonicFibreAmplitudes
            n k L hn target)]
      ring
    _ = ∑ source : Jacobi.Index k L,
          (∑ target : Jacobi.Index k L,
            sourceAdjacentBlockCoefficient
              n k L hn target source *
              HarmonicCertificateAssembly.harmonicFibreAmplitudes
                n k L hn target *
              Real.sqrt
                (SourceJacobiWeights.sourceChannelCoefficient
                  n k L source target)) *
            ⟪block source, degreeFibre source x u⟫_ℝ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro source hsource
      rw [Finset.sum_mul]
    _ = Real.sqrt (Jacobi.topEigenvalue n k L) *
          (∑ source : Jacobi.Index k L,
            HarmonicCertificateAssembly.harmonicFibreAmplitudes
              n k L hn source *
              ⟪block source, degreeFibre source x u⟫_ℝ) := by
      simp_rw [sourceAdjacentBlockCoefficient_amplitude_sum hn hkl]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro source hsource
      ring
    _ = _ := by
      rw [harmonicWeightedFibre_ambient_inner]

def spectralMatrixEmbeddingLinearMap
    (n k L : ℕ)
    (row : CertificateAmbient n k L →ₗᵢ[ℝ]
      HarmonicRowChannelSpace n k L) :
    ProjectionMatrixSpace n k L →ₗ[ℝ]
      ProjectionChannelSpace n k L where
  toFun M := WithLp.toLp 2
    (Fin.cases (0 : ProjectionMatrixSpace n k L)
      (fun a : Fin n => WithLp.toLp 2
        (fun j : Fin (truncatedHarmonicDimension n k L) =>
          row (M j) a)))
  map_add' M N := by
    apply PiLp.ext
    intro a
    induction a using Fin.cases with
    | zero => simp
    | succ a =>
      apply PiLp.ext
      intro j
      simp
  map_smul' c M := by
    apply PiLp.ext
    intro a
    induction a using Fin.cases with
    | zero => simp
    | succ a =>
      apply PiLp.ext
      intro j
      simp

@[simp] theorem spectralMatrixEmbeddingLinearMap_zero
    (n k L : ℕ)
    (row : CertificateAmbient n k L →ₗᵢ[ℝ]
      HarmonicRowChannelSpace n k L)
    (M : ProjectionMatrixSpace n k L) :
    spectralMatrixEmbeddingLinearMap n k L row M
      (0 : Fin (n + 1)) = 0 := rfl

theorem spectralMatrixEmbeddingLinearMap_inner
    (n k L : ℕ)
    (row : CertificateAmbient n k L →ₗᵢ[ℝ]
      HarmonicRowChannelSpace n k L)
    (M N : ProjectionMatrixSpace n k L) :
    ⟪spectralMatrixEmbeddingLinearMap n k L row M,
      spectralMatrixEmbeddingLinearMap n k L row N⟫_ℝ =
      ⟪M, N⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [spectralMatrixEmbeddingLinearMap_zero,
    inner_zero_left, zero_add]
  simp_rw [PiLp.inner_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  change
    (∑ a : Fin n, ⟪row (M j) a, row (N j) a⟫_ℝ) =
      ⟪M j, N j⟫_ℝ
  rw [← PiLp.inner_apply, row.inner_map_map]

def spectralMatrixEmbedding
    (n k L : ℕ)
    (row : CertificateAmbient n k L →ₗᵢ[ℝ]
      HarmonicRowChannelSpace n k L) :
    ProjectionMatrixSpace n k L →ₗᵢ[ℝ]
      ProjectionChannelSpace n k L where
  toLinearMap := spectralMatrixEmbeddingLinearMap n k L row
  norm_map' := by
    intro M
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
      spectralMatrixEmbeddingLinearMap_inner n k L row]

abbrev ProjectionChannelIndex (n k L : ℕ) :=
  Σ _ : Fin (n + 1), MatrixCoordinateIndex n k L

def projectionChannelDimension (n k L : ℕ) : ℕ :=
  Fintype.card (ProjectionChannelIndex n k L)

def fibreProjection {n k L : ℕ}
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x : Euclidean n) :
    CertificateAmbient n k L →ₗ[ℝ] CertificateAmbient n k L :=
  (f x).toLinearMap ∘ₗ (f x).adjoint

def projectionMatrixFeature {n k L : ℕ}
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x : Euclidean n) : ProjectionMatrixSpace n k L :=
  WithLp.toLp 2 (fun i : Fin (truncatedHarmonicDimension n k L) =>
    fibreProjection f x (certificateAmbientBasis n k L i))

theorem projectionMatrixFeature_inner {n k L : ℕ}
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x y : Euclidean n) :
    ⟪projectionMatrixFeature f x,
      projectionMatrixFeature f y⟫_ℝ =
      isometricPackingKernel f x y := by
  rfl

def projectionMatrixFlatten (n k L : ℕ) :
    ProjectionMatrixSpace n k L ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (MatrixCoordinateIndex n k L) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2
    (fun (_ : Fin (truncatedHarmonicDimension n k L))
      (_ : Fin (truncatedHarmonicDimension n k L)) => ℝ)).symm

def projectionChannelFlatten (n k L : ℕ) :
    ProjectionChannelSpace n k L ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (ProjectionChannelIndex n k L) :=
  (LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : Fin (n + 1) => projectionMatrixFlatten n k L)).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2
      (fun (_ : Fin (n + 1))
        (_ : MatrixCoordinateIndex n k L) => ℝ)).symm

def projectionChannelEuclideanEquiv (n k L : ℕ) :
    ProjectionChannelSpace n k L ≃ₗᵢ[ℝ]
      Euclidean (projectionChannelDimension n k L) :=
  (projectionChannelFlatten n k L).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Fintype.equivFin (ProjectionChannelIndex n k L)))

def rawLiftChannel {n k L : ℕ}
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x : Euclidean n) : ProjectionChannelSpace n k L :=
  WithLp.toLp 2
    (Fin.cases (0 : ProjectionMatrixSpace n k L)
      (fun a : Fin n => x a • projectionMatrixFeature f x))

@[simp] theorem rawLiftChannel_zero {n k L : ℕ}
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x : Euclidean n) :
    rawLiftChannel f x (0 : Fin (n + 1)) = 0 := by
  rfl

@[simp] theorem rawLiftChannel_succ {n k L : ℕ}
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x : Euclidean n) (a : Fin n) :
    rawLiftChannel f x a.succ =
      x a • projectionMatrixFeature f x := by
  rfl

theorem rawLiftChannel_inner {n k L : ℕ}
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x y : Euclidean n) :
    ⟪rawLiftChannel f x, rawLiftChannel f y⟫_ℝ =
      ⟪x, y⟫_ℝ * isometricPackingKernel f x y := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [rawLiftChannel_zero, rawLiftChannel_succ,
    inner_zero_left, zero_add, real_inner_smul_left,
    real_inner_smul_right]
  calc
    (∑ a : Fin n,
      y a * (x a *
        ⟪projectionMatrixFeature f x,
          projectionMatrixFeature f y⟫_ℝ)) =
      (∑ a : Fin n, x a * y a) *
        ⟪projectionMatrixFeature f x,
          projectionMatrixFeature f y⟫_ℝ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        ring
    _ = ⟪x, y⟫_ℝ * isometricPackingKernel f x y := by
      rw [projectionMatrixFeature_inner]
      congr 1
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro a ha
      simp [mul_comm]

def firstFibreIndex (n k : ℕ) (hn : 3 ≤ n) :
    Fin (Gegenbauer.fibreDimension n k) :=
  ⟨0, Gegenbauer.fibreDimension_pos hn k⟩

def firstFibreVector (n k : ℕ) (hn : 3 ≤ n) :
    CertificateFibre n k :=
  certificateFibreBasis n k (firstFibreIndex n k hn)

@[simp] theorem firstFibreVector_inner_basis
    (n k : ℕ) (hn : 3 ≤ n)
    (i : Fin (Gegenbauer.fibreDimension n k)) :
    ⟪firstFibreVector n k hn, certificateFibreBasis n k i⟫_ℝ =
      if i = firstFibreIndex n k hn then 1 else 0 := by
  classical
  simp [firstFibreVector, certificateFibreBasis,
    EuclideanSpace.inner_single_left, eq_comm]

def rankOneChannelMap
    (n k L : ℕ) (hn : 3 ≤ n)
    (v : ProjectionChannelSpace n k L) :
    CertificateFibre n k →ₗ[ℝ] ProjectionChannelSpace n k L where
  toFun u := ⟪firstFibreVector n k hn, u⟫_ℝ • v
  map_add' := by
    intro u w
    rw [inner_add_right, add_smul]
  map_smul' := by
    intro c u
    rw [real_inner_smul_right, mul_smul]
    rfl

@[simp] theorem rankOneChannelMap_apply
    (n k L : ℕ) (hn : 3 ≤ n)
    (v : ProjectionChannelSpace n k L)
    (u : CertificateFibre n k) :
    rankOneChannelMap n k L hn v u =
      ⟪firstFibreVector n k hn, u⟫_ℝ • v := rfl

theorem rankOneChannelMap_kernel
    {α : Type*} (n k L : ℕ) (hn : 3 ≤ n)
    (v : α → ProjectionChannelSpace n k L) (x y : α) :
    finiteHilbertSchmidtKernel (certificateFibreBasis n k)
      (fun z => rankOneChannelMap n k L hn (v z)) x y =
      ⟪v x, v y⟫_ℝ := by
  classical
  unfold finiteHilbertSchmidtKernel
  rw [Finset.sum_eq_single (firstFibreIndex n k hn)]
  · simp [rankOneChannelMap_apply,
      firstFibreVector_inner_basis]
  · intro i hi hne
    simp [rankOneChannelMap_apply,
      firstFibreVector_inner_basis, hne]
  · simp

def embeddedBulkChannel {n k L : ℕ}
    (embedding : ProjectionMatrixSpace n k L →ₗᵢ[ℝ]
      ProjectionChannelSpace n k L)
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x : Euclidean n) : ProjectionChannelSpace n k L :=
  embedding (projectionMatrixFeature f x)

theorem embeddedBulkChannel_inner {n k L : ℕ}
    (embedding : ProjectionMatrixSpace n k L →ₗᵢ[ℝ]
      ProjectionChannelSpace n k L)
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x y : Euclidean n) :
    ⟪embeddedBulkChannel embedding f x,
      embeddedBulkChannel embedding f y⟫_ℝ =
      isometricPackingKernel f x y := by
  unfold embeddedBulkChannel
  rw [embedding.inner_map_map, projectionMatrixFeature_inner]

structure SourceSpectralRowData
    (n k L : ℕ)
    (fibre : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L) where
  row : CertificateAmbient n k L →ₗᵢ[ℝ]
    HarmonicRowChannelSpace n k L
  spectralCoefficient : ℝ
  spectralCoefficient_sq :
    spectralCoefficient ^ 2 = Jacobi.topEigenvalue n k L
  adjoint_axis_fibre :
    ∀ x ∈ unitSphere n, ∀ u : CertificateFibre n k,
      row.adjoint
        (harmonicAxisTensor n k L x (fibre x u)) =
          spectralCoefficient • fibre x u

def sourceSpectralRowDataOfAdjacent
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (adjacent : SourceAdjacentChannelData n k L degreeFibre) :
    SourceSpectralRowData n k L
      (HarmonicCertificateAssembly.harmonicWeightedFibre
        n k L hn (Nat.le_of_lt hkl) degreeFibre) where
  row := sourceAdjacentHarmonicRow hn hkl degreeFibre adjacent
  spectralCoefficient := Real.sqrt (Jacobi.topEigenvalue n k L)
  spectralCoefficient_sq := Real.sq_sqrt
    (HarmonicPerronPositivity.topEigenvalue_pos_of_lt
      hn hkl).le
  adjoint_axis_fibre := by
    intro x hx u
    apply ext_inner_left ℝ
    intro z
    rw [LinearMap.adjoint_inner_right, real_inner_smul_right]
    exact sourceAdjacentHarmonicRow_inner_axis_fibre
      hn hkl degreeFibre adjacent x hx u z

theorem sourceSpectralBulk_lift_inner
    {n k L : ℕ}
    (fibre : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (source : SourceSpectralRowData n k L fibre)
    (x y : Euclidean n) (hy : y ∈ unitSphere n) :
    ⟪embeddedBulkChannel
        (spectralMatrixEmbedding n k L source.row) fibre x,
      rawLiftChannel fibre y⟫_ℝ =
        source.spectralCoefficient *
          isometricPackingKernel fibre x y := by
  classical
  unfold embeddedBulkChannel
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [rawLiftChannel_zero, inner_zero_right, zero_add]
  calc
    (∑ a : Fin n,
      ⟪(spectralMatrixEmbedding n k L source.row
          (projectionMatrixFeature fibre x)) a.succ,
        rawLiftChannel fibre y a.succ⟫_ℝ) =
      ∑ a : Fin n,
        ∑ j : Fin (truncatedHarmonicDimension n k L),
          ⟪(spectralMatrixEmbedding n k L source.row
              (projectionMatrixFeature fibre x)) a.succ j,
            rawLiftChannel fibre y a.succ j⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [PiLp.inner_apply]
    _ = ∑ j : Fin (truncatedHarmonicDimension n k L),
      ∑ a : Fin n,
        ⟪(spectralMatrixEmbedding n k L source.row
            (projectionMatrixFeature fibre x)) a.succ j,
          rawLiftChannel fibre y a.succ j⟫_ℝ := by
      rw [Finset.sum_comm]
    _ =
      ∑ j : Fin (truncatedHarmonicDimension n k L),
        source.spectralCoefficient *
          ⟪projectionMatrixFeature fibre x j,
            projectionMatrixFeature fibre y j⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro j hj
      change
        (∑ a : Fin n,
          ⟪source.row (projectionMatrixFeature fibre x j) a,
            y a • projectionMatrixFeature fibre y j⟫_ℝ) =
          source.spectralCoefficient *
            ⟪projectionMatrixFeature fibre x j,
              projectionMatrixFeature fibre y j⟫_ℝ
      calc
        (∑ a : Fin n,
          ⟪source.row (projectionMatrixFeature fibre x j) a,
            y a • projectionMatrixFeature fibre y j⟫_ℝ) =
          ⟪source.row (projectionMatrixFeature fibre x j),
            harmonicAxisTensor n k L y
              (projectionMatrixFeature fibre y j)⟫_ℝ := by
              rw [PiLp.inner_apply]
              rfl
        _ =
          ⟪projectionMatrixFeature fibre x j,
            source.row.adjoint
              (harmonicAxisTensor n k L y
                (projectionMatrixFeature fibre y j))⟫_ℝ := by
              exact (LinearMap.adjoint_inner_right
                source.row.toLinearMap
                (projectionMatrixFeature fibre x j)
                (harmonicAxisTensor n k L y
                  (projectionMatrixFeature fibre y j))).symm
        _ =
          ⟪projectionMatrixFeature fibre x j,
            source.spectralCoefficient •
              projectionMatrixFeature fibre y j⟫_ℝ := by
              congr 1
              change
                source.row.adjoint
                  (harmonicAxisTensor n k L y
                    (fibre y
                      ((fibre y).adjoint
                        (certificateAmbientBasis n k L j)))) =
                  source.spectralCoefficient •
                    fibre y
                      ((fibre y).adjoint
                        (certificateAmbientBasis n k L j))
              exact source.adjoint_axis_fibre y hy
                ((fibre y).adjoint
                  (certificateAmbientBasis n k L j))
        _ = _ := by
          rw [real_inner_smul_right]
    _ = source.spectralCoefficient *
          isometricPackingKernel fibre x y := by
      rw [← Finset.mul_sum, ← PiLp.inner_apply,
        projectionMatrixFeature_inner]

def euclideanChannelFeatureMap
    (n k L : ℕ) (hn : 3 ≤ n)
    (v : ProjectionChannelSpace n k L) :
    CertificateFibre n k →ₗ[ℝ]
      Euclidean (projectionChannelDimension n k L) :=
  (projectionChannelEuclideanEquiv n k L).toLinearMap ∘ₗ
    rankOneChannelMap n k L hn v

theorem euclideanChannelFeatureMap_inner
    (n k L : ℕ) (hn : 3 ≤ n)
    (v w : ProjectionChannelSpace n k L)
    (u z : CertificateFibre n k) :
    ⟪euclideanChannelFeatureMap n k L hn v u,
      euclideanChannelFeatureMap n k L hn w z⟫_ℝ =
      ⟪firstFibreVector n k hn, u⟫_ℝ *
        (⟪firstFibreVector n k hn, z⟫_ℝ *
          ⟪v, w⟫_ℝ) := by
  change
    ⟪projectionChannelEuclideanEquiv n k L
        (rankOneChannelMap n k L hn v u),
      projectionChannelEuclideanEquiv n k L
        (rankOneChannelMap n k L hn w z)⟫_ℝ = _
  rw [(projectionChannelEuclideanEquiv n k L).inner_map_map]
  change
    ⟪⟪firstFibreVector n k hn, u⟫_ℝ • v,
      ⟪firstFibreVector n k hn, z⟫_ℝ • w⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right]

theorem euclideanChannelFeatureMap_kernel
    {α : Type*} (n k L : ℕ) (hn : 3 ≤ n)
    (v : α → ProjectionChannelSpace n k L) (x y : α) :
    finiteHilbertSchmidtKernel (certificateFibreBasis n k)
      (fun z => euclideanChannelFeatureMap n k L hn (v z)) x y =
      ⟪v x, v y⟫_ℝ := by
  calc
    finiteHilbertSchmidtKernel (certificateFibreBasis n k)
        (fun z => euclideanChannelFeatureMap n k L hn (v z)) x y =
      finiteHilbertSchmidtKernel (certificateFibreBasis n k)
        (fun z => rankOneChannelMap n k L hn (v z)) x y := by
      unfold finiteHilbertSchmidtKernel
      apply Finset.sum_congr rfl
      intro i hi
      change
        ⟪projectionChannelEuclideanEquiv n k L
            (rankOneChannelMap n k L hn (v x)
              (certificateFibreBasis n k i)),
          projectionChannelEuclideanEquiv n k L
            (rankOneChannelMap n k L hn (v y)
              (certificateFibreBasis n k i))⟫_ℝ = _
      exact (projectionChannelEuclideanEquiv n k L).inner_map_map _ _
    _ = ⟪v x, v y⟫_ℝ :=
      rankOneChannelMap_kernel n k L hn v x y

def bulkCoordinateMap {n k L : ℕ}
    (hn : 3 ≤ n)
    (embedding : ProjectionMatrixSpace n k L →ₗᵢ[ℝ]
      ProjectionChannelSpace n k L)
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x : Euclidean n) :
    CertificateFibre n k →ₗ[ℝ]
      Euclidean (projectionChannelDimension n k L) :=
  euclideanChannelFeatureMap n k L hn
    (embeddedBulkChannel embedding f x)

def liftCoordinateMap {n k L : ℕ}
    (hn : 3 ≤ n)
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x : Euclidean n) :
    CertificateFibre n k →ₗ[ℝ]
      Euclidean (projectionChannelDimension n k L) :=
  euclideanChannelFeatureMap n k L hn (rawLiftChannel f x)

theorem bulkCoordinateMap_kernel {n k L : ℕ}
    (hn : 3 ≤ n)
    (embedding : ProjectionMatrixSpace n k L →ₗᵢ[ℝ]
      ProjectionChannelSpace n k L)
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x y : Euclidean n) :
    finiteHilbertSchmidtKernel (certificateFibreBasis n k)
      (bulkCoordinateMap hn embedding f) x y =
      isometricPackingKernel f x y := by
  calc
    finiteHilbertSchmidtKernel (certificateFibreBasis n k)
        (bulkCoordinateMap hn embedding f) x y =
      ⟪embeddedBulkChannel embedding f x,
        embeddedBulkChannel embedding f y⟫_ℝ :=
      euclideanChannelFeatureMap_kernel n k L hn
        (embeddedBulkChannel embedding f) x y
    _ = isometricPackingKernel f x y :=
      embeddedBulkChannel_inner embedding f x y

theorem liftCoordinateMap_kernel {n k L : ℕ}
    (hn : 3 ≤ n)
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x y : Euclidean n) :
    finiteHilbertSchmidtKernel (certificateFibreBasis n k)
      (liftCoordinateMap hn f) x y =
      ⟪x, y⟫_ℝ * isometricPackingKernel f x y := by
  calc
    finiteHilbertSchmidtKernel (certificateFibreBasis n k)
        (liftCoordinateMap hn f) x y =
      ⟪rawLiftChannel f x, rawLiftChannel f y⟫_ℝ :=
      euclideanChannelFeatureMap_kernel n k L hn
        (rawLiftChannel f) x y
    _ = ⟪x, y⟫_ℝ * isometricPackingKernel f x y :=
      rawLiftChannel_inner f x y

theorem sourceSpectralBulk_lift_basis_inner
    {n k L : ℕ} (hn : 3 ≤ n)
    (fibre : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (source : SourceSpectralRowData n k L fibre)
    (x y : Euclidean n) (hy : y ∈ unitSphere n)
    (i : Fin (Gegenbauer.fibreDimension n k)) :
    ⟪bulkCoordinateMap hn
        (spectralMatrixEmbedding n k L source.row) fibre x
        (certificateFibreBasis n k i),
      liftCoordinateMap hn fibre y
        (certificateFibreBasis n k i)⟫_ℝ =
      source.spectralCoefficient *
        ⟪bulkCoordinateMap hn
            (spectralMatrixEmbedding n k L source.row) fibre x
            (certificateFibreBasis n k i),
          bulkCoordinateMap hn
            (spectralMatrixEmbedding n k L source.row) fibre y
            (certificateFibreBasis n k i)⟫_ℝ := by
  change
    ⟪euclideanChannelFeatureMap n k L hn
        (embeddedBulkChannel
          (spectralMatrixEmbedding n k L source.row) fibre x)
        (certificateFibreBasis n k i),
      euclideanChannelFeatureMap n k L hn
        (rawLiftChannel fibre y)
        (certificateFibreBasis n k i)⟫_ℝ =
      source.spectralCoefficient *
        ⟪euclideanChannelFeatureMap n k L hn
            (embeddedBulkChannel
              (spectralMatrixEmbedding n k L source.row) fibre x)
            (certificateFibreBasis n k i),
          euclideanChannelFeatureMap n k L hn
            (embeddedBulkChannel
              (spectralMatrixEmbedding n k L source.row) fibre y)
            (certificateFibreBasis n k i)⟫_ℝ
  rw [euclideanChannelFeatureMap_inner,
    euclideanChannelFeatureMap_inner,
    sourceSpectralBulk_lift_inner fibre source x y hy,
    embeddedBulkChannel_inner]
  ring

structure SpectralChannelRemainder
    (n k L : ℕ) (hn : 3 ≤ n)
    (fibre : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (embedding : ProjectionMatrixSpace n k L →ₗᵢ[ℝ]
      ProjectionChannelSpace n k L) where
  spectralCoefficient : ℝ
  spectralCoefficient_sq :
    spectralCoefficient ^ 2 = Jacobi.topEigenvalue n k L
  boundary : Euclidean n → CertificateFibre n k →ₗ[ℝ]
    Euclidean (projectionChannelDimension n k L)
  remainder : Euclidean n → CertificateFibre n k →ₗ[ℝ]
    Euclidean (projectionChannelDimension n k L)
  decomposition : ∀ x ∈ unitSphere n,
    liftCoordinateMap hn fibre x =
      spectralCoefficient • bulkCoordinateMap hn embedding fibre x +
      (1 : ℝ) • boundary x + remainder x
  bulk_boundary_orthogonal :
    ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
      ∀ i : Fin (Gegenbauer.fibreDimension n k),
        ⟪bulkCoordinateMap hn embedding fibre x
            (certificateFibreBasis n k i),
          boundary y (certificateFibreBasis n k i)⟫_ℝ = 0
  bulk_remainder_orthogonal :
    ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
      ∀ i : Fin (Gegenbauer.fibreDimension n k),
        ⟪bulkCoordinateMap hn embedding fibre x
            (certificateFibreBasis n k i),
          remainder y (certificateFibreBasis n k i)⟫_ℝ = 0
  boundary_remainder_orthogonal :
    ∀ x ∈ unitSphere n, ∀ y ∈ unitSphere n,
      ∀ i : Fin (Gegenbauer.fibreDimension n k),
        ⟪boundary x (certificateFibreBasis n k i),
          remainder y (certificateFibreBasis n k i)⟫_ℝ = 0

def sourceSpectralResidual
    {n k L : ℕ} (hn : 3 ≤ n)
    (fibre : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (source : SourceSpectralRowData n k L fibre)
    (x : Euclidean n) :
    CertificateFibre n k →ₗ[ℝ]
      Euclidean (projectionChannelDimension n k L) :=
  liftCoordinateMap hn fibre x -
    source.spectralCoefficient •
      bulkCoordinateMap hn
        (spectralMatrixEmbedding n k L source.row) fibre x

theorem sourceSpectralBulk_residual_orthogonal
    {n k L : ℕ} (hn : 3 ≤ n)
    (fibre : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (source : SourceSpectralRowData n k L fibre)
    (x y : Euclidean n) (hy : y ∈ unitSphere n)
    (i : Fin (Gegenbauer.fibreDimension n k)) :
    ⟪bulkCoordinateMap hn
        (spectralMatrixEmbedding n k L source.row) fibre x
        (certificateFibreBasis n k i),
      sourceSpectralResidual hn fibre source y
        (certificateFibreBasis n k i)⟫_ℝ = 0 := by
  unfold sourceSpectralResidual
  simp only [LinearMap.sub_apply, LinearMap.smul_apply,
    inner_sub_right, real_inner_smul_right]
  rw [sourceSpectralBulk_lift_basis_inner
    hn fibre source x y hy i]
  ring

def sourceSpectralChannelRemainder
    {n k L : ℕ} (hn : 3 ≤ n)
    (fibre : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (source : SourceSpectralRowData n k L fibre) :
    SpectralChannelRemainder n k L hn fibre
      (spectralMatrixEmbedding n k L source.row) where
  spectralCoefficient := source.spectralCoefficient
  spectralCoefficient_sq := source.spectralCoefficient_sq
  boundary := fun _ => 0
  remainder := sourceSpectralResidual hn fibre source
  decomposition := by
    intro x hx
    unfold sourceSpectralResidual
    simp [sub_eq_add_neg]
  bulk_boundary_orthogonal := by
    intro x hx y hy i
    simp
  bulk_remainder_orthogonal := by
    intro x hx y hy i
    exact sourceSpectralBulk_residual_orthogonal
      hn fibre source x y hy i
  boundary_remainder_orthogonal := by
    intro x hx y hy i
    simp

def toHarmonicCoordinateData
    (n k L : ℕ) (hn : 3 ≤ n)
    (fibre : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (embedding : ProjectionMatrixSpace n k L →ₗᵢ[ℝ]
      ProjectionChannelSpace n k L)
    (spectral : SpectralChannelRemainder n k L hn fibre embedding) :
    HarmonicCertificateAssembly.HarmonicCoordinateData n k L fibre where
  coordinateDimension := projectionChannelDimension n k L
  lift := liftCoordinateMap hn fibre
  bulk := bulkCoordinateMap hn embedding fibre
  boundary := spectral.boundary
  remainder := spectral.remainder
  spectralCoefficient := spectral.spectralCoefficient
  spectralCoefficient_sq := spectral.spectralCoefficient_sq
  decomposition := spectral.decomposition
  lift_kernel := fun x _hx y _hy =>
    liftCoordinateMap_kernel hn fibre x y
  bulk_kernel := fun x _hx y _hy =>
    bulkCoordinateMap_kernel hn embedding fibre x y
  bulk_boundary_orthogonal := spectral.bulk_boundary_orthogonal
  bulk_remainder_orthogonal := spectral.bulk_remainder_orthogonal
  boundary_remainder_orthogonal :=
    spectral.boundary_remainder_orthogonal

def assembleFiniteGramCertificateOfSpectralRemainder
    (n k L : ℕ) (hn : 3 ≤ n) (hkl : k ≤ L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (embedding : ProjectionMatrixSpace n k L →ₗᵢ[ℝ]
      ProjectionChannelSpace n k L)
    (spectral : SpectralChannelRemainder n k L hn
      (HarmonicCertificateAssembly.harmonicWeightedFibre
        n k L hn hkl degreeFibre) embedding) :
    FiniteGramCertificate n k L :=
  HarmonicCertificateAssembly.assembleFiniteGramCertificate
    n k L hn hkl degreeFibre
      (toHarmonicCoordinateData n k L hn
        (HarmonicCertificateAssembly.harmonicWeightedFibre
          n k L hn hkl degreeFibre)
        embedding spectral)

def assembleFiniteGramCertificateOfSourceRow
    (n k L : ℕ) (hn : 3 ≤ n) (hkl : k ≤ L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (source : SourceSpectralRowData n k L
      (HarmonicCertificateAssembly.harmonicWeightedFibre
        n k L hn hkl degreeFibre)) :
    FiniteGramCertificate n k L :=
  assembleFiniteGramCertificateOfSpectralRemainder
    n k L hn hkl degreeFibre
      (spectralMatrixEmbedding n k L source.row)
      (sourceSpectralChannelRemainder hn
        (HarmonicCertificateAssembly.harmonicWeightedFibre
          n k L hn hkl degreeFibre) source)

theorem sphericalCode_bound_of_sourceSpectralRow
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k ≤ L)
    (degreeFibre : (i : Jacobi.Index k L) → Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ]
        CertificateDegreeAmbient n k L i)
    (source : SourceSpectralRowData n k L
      (HarmonicCertificateAssembly.harmonicWeightedFibre
        n k L hn hkl degreeFibre))
    {s : ℝ} (hs : s ≤ 1)
    (hgap : s < Jacobi.topEigenvalue n k L)
    (C : SphericalCode n s) :
    (C.points.card : ℝ) ≤
      ((1 - s) / (Jacobi.topEigenvalue n k L - s)) *
        ((truncatedHarmonicDimension n k L : ℝ) /
          (Gegenbauer.fibreDimension n k : ℝ)) :=
  finiteGramCertificate_sphericalCode_bound hn hkl
    (assembleFiniteGramCertificateOfSourceRow
      n k L hn hkl degreeFibre source)
    hs hgap C

end HarmonicCoordinateChannels

end

end SpherePacking
