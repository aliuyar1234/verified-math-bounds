import Dobrowolski.Spherical.Upstream.Projection

/-!
Finite spherical-code estimates adapted from OpenAI's ten-proofs, MetricCodes.lean.
Revision 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6. Distributed under the Apache
License, Version 2.0. See the accompanying LICENSE file.
-/

namespace SpherePacking

noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
namespace HarmonicAdjacentChannelTransport

open HarmonicCertificateAssembly
open HarmonicCoordinateChannels
open HarmonicCoordinateOperators

def harmonicDegreeCastLinearMap
    (n r s : ℕ) (h : r = s) :
    HarmonicSpace n r →ₗ[ℝ] HarmonicSpace n s where
  toFun p := ⟨p.1, by simpa [h] using p.property⟩
  map_add' p q := by
    apply Subtype.ext
    rfl
  map_smul' c p := by
    apply Subtype.ext
    rfl

theorem harmonicDegreeCastLinearMap_inner
    (n r s : ℕ) (h : r = s)
    (p q : HarmonicSpace n r) :
    ⟪harmonicDegreeCastLinearMap n r s h p,
      harmonicDegreeCastLinearMap n r s h q⟫_ℝ =
      ⟪p, q⟫_ℝ := by
  rw [Fischer.harmonic_inner_eq,
    Fischer.harmonicInner_eq_polynomialInner,
    Fischer.harmonic_inner_eq,
    Fischer.harmonicInner_eq_polynomialInner]
  rfl

def harmonicDegreeCast
    (n r s : ℕ) (h : r = s) :
    HarmonicSpace n r →ₗᵢ[ℝ] HarmonicSpace n s :=
  (harmonicDegreeCastLinearMap n r s h).isometryOfInner
    (harmonicDegreeCastLinearMap_inner n r s h)

@[simp] theorem harmonicDegreeCast_adjoint_apply
    (n r s : ℕ) (h : r = s)
    (p : HarmonicSpace n s) :
    (harmonicDegreeCast n r s h).toLinearMap.adjoint p =
      harmonicDegreeCast n s r h.symm p := by
  subst s
  apply ext_inner_left ℝ
  intro q
  rw [LinearMap.adjoint_inner_right]
  rfl

theorem transportedIsometry_adjoint
    {E F G B : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G]
    [FiniteDimensional ℝ B]
    (T : F →ₗᵢ[ℝ] G)
    (A : E →ₗᵢ[ℝ] F)
    (e : E ≃ₗᵢ[ℝ] B)
    (z : F) :
    (T.comp (A.comp e.symm.toLinearIsometry)).toLinearMap.adjoint
        (T z) =
      e (A.toLinearMap.adjoint z) := by
  apply ext_inner_left ℝ
  intro v
  calc
    ⟪v,
      (T.comp (A.comp e.symm.toLinearIsometry)).toLinearMap.adjoint
        (T z)⟫_ℝ =
      ⟪T (A (e.symm v)), T z⟫_ℝ :=
        LinearMap.adjoint_inner_right
          (T.comp (A.comp e.symm.toLinearIsometry)).toLinearMap
          v (T z)
    _ = ⟪A (e.symm v), z⟫_ℝ := T.inner_map_map _ _
    _ = ⟪e.symm v, A.toLinearMap.adjoint z⟫_ℝ :=
      (LinearMap.adjoint_inner_right A.toLinearMap
        (e.symm v) z).symm
    _ = ⟪v, e (A.toLinearMap.adjoint z)⟫_ℝ := by
      have he := e.inner_map_map (e.symm v)
        (A.toLinearMap.adjoint z)
      simpa only [e.apply_symm_apply] using he.symm

def coordinateHarmonicDegreeCastLinearMap
    (n r s : ℕ) (h : r = s) :
    CoordinateHarmonicSpace n r →ₗ[ℝ]
      CoordinateHarmonicSpace n s where
  toFun z := WithLp.toLp 2
    (fun a : Fin n => harmonicDegreeCast n r s h (z a))
  map_add' z w := by
    apply PiLp.ext
    intro a
    exact (harmonicDegreeCast n r s h).map_add (z a) (w a)
  map_smul' c z := by
    apply PiLp.ext
    intro a
    exact (harmonicDegreeCast n r s h).map_smul c (z a)

theorem coordinateHarmonicDegreeCastLinearMap_inner
    (n r s : ℕ) (h : r = s)
    (z w : CoordinateHarmonicSpace n r) :
    ⟪coordinateHarmonicDegreeCastLinearMap n r s h z,
      coordinateHarmonicDegreeCastLinearMap n r s h w⟫_ℝ =
      ⟪z, w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact (harmonicDegreeCast n r s h).inner_map_map (z a) (w a)

def coordinateHarmonicDegreeCast
    (n r s : ℕ) (h : r = s) :
    CoordinateHarmonicSpace n r →ₗᵢ[ℝ]
      CoordinateHarmonicSpace n s :=
  (coordinateHarmonicDegreeCastLinearMap n r s h).isometryOfInner
    (coordinateHarmonicDegreeCastLinearMap_inner n r s h)

@[simp] theorem coordinateHarmonicDegreeCast_adjoint_apply
    (n r s : ℕ) (h : r = s)
    (z : CoordinateHarmonicSpace n s) :
    (coordinateHarmonicDegreeCast n r s h).toLinearMap.adjoint z =
      coordinateHarmonicDegreeCast n s r h.symm z := by
  subst s
  apply ext_inner_left ℝ
  intro w
  rw [LinearMap.adjoint_inner_right]
  rfl

theorem coordinateHarmonicDegreeCast_axis
    (n r s : ℕ) (h : r = s)
    (x : Euclidean n) (p : HarmonicSpace n r) :
    coordinateHarmonicDegreeCast n r s h
      (HarmonicSourceProjection.harmonicAxisTensor n r x p) =
      HarmonicSourceProjection.harmonicAxisTensor n s x
        (harmonicDegreeCast n r s h p) := by
  apply PiLp.ext
  intro a
  change
    harmonicDegreeCast n r s h (x a • p) =
      x a • harmonicDegreeCast n r s h p
  exact (harmonicDegreeCast n r s h).map_smul (x a) p

def coordinateDegreeTransportLinearMap
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (i : Jacobi.Index k L) :
    CoordinateHarmonicSpace n (k + i.val) →ₗ[ℝ]
      HarmonicDegreeRowChannelSpace n k L i where
  toFun z := WithLp.toLp 2
    (fun a : Fin n =>
      harmonicDegreeEuclideanEquiv n k L (by omega) i (z a))
  map_add' z w := by
    apply PiLp.ext
    intro a
    exact (harmonicDegreeEuclideanEquiv n k L
      (by omega) i).map_add (z a) (w a)
  map_smul' c z := by
    apply PiLp.ext
    intro a
    exact (harmonicDegreeEuclideanEquiv n k L
      (by omega) i).map_smul c (z a)

theorem coordinateDegreeTransportLinearMap_inner
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (i : Jacobi.Index k L)
    (z w : CoordinateHarmonicSpace n (k + i.val)) :
    ⟪coordinateDegreeTransportLinearMap hn k L i z,
      coordinateDegreeTransportLinearMap hn k L i w⟫_ℝ =
      ⟪z, w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact (harmonicDegreeEuclideanEquiv n k L
    (by omega) i).inner_map_map (z a) (w a)

def coordinateDegreeTransport
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (i : Jacobi.Index k L) :
    CoordinateHarmonicSpace n (k + i.val) →ₗᵢ[ℝ]
      HarmonicDegreeRowChannelSpace n k L i :=
  (coordinateDegreeTransportLinearMap hn k L i).isometryOfInner
    (coordinateDegreeTransportLinearMap_inner hn k L i)

theorem coordinateDegreeTransport_axis
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (i : Jacobi.Index k L)
    (x : Euclidean n) (p : HarmonicSpace n (k + i.val)) :
    coordinateDegreeTransport hn k L i
        (HarmonicSourceProjection.harmonicAxisTensor
          n (k + i.val) x p) =
      harmonicDegreeAxisTensor n k L i x
        (harmonicDegreeEuclideanEquiv n k L (by omega) i p) := by
  apply PiLp.ext
  intro a
  change
    harmonicDegreeEuclideanEquiv n k L (by omega) i
        (x a • p) =
      x a • harmonicDegreeEuclideanEquiv n k L
        (by omega) i p
  exact (harmonicDegreeEuclideanEquiv n k L
    (by omega) i).map_smul (x a) p

def upperAdjacentChannel
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (target source : Jacobi.Index k L)
    (hadjacent : target.val + 1 = source.val) :
    CertificateDegreeAmbient n k L source →ₗᵢ[ℝ]
      HarmonicDegreeRowChannelSpace n k L target :=
  (coordinateDegreeTransport hn k L target).comp
    ((upperChannelIsometry (show 0 < n by omega)
      (k + target.val)).comp
        ((harmonicDegreeCast n (k + source.val)
          ((k + target.val) + 1) (by omega)).comp
            (harmonicDegreeEuclideanEquiv n k L
              (by omega) source).symm.toLinearIsometry))

def lowerAdjacentChannel
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (target source : Jacobi.Index k L)
    (hadjacent : source.val + 1 = target.val) :
    CertificateDegreeAmbient n k L source →ₗᵢ[ℝ]
      HarmonicDegreeRowChannelSpace n k L target :=
  (coordinateDegreeTransport hn k L target).comp
    ((coordinateHarmonicDegreeCast n
      ((k + source.val) + 1) (k + target.val)
        (by omega)).comp
      ((lowerChannelIsometry hn (k + source.val)).comp
        (harmonicDegreeEuclideanEquiv n k L
          (by omega) source).symm.toLinearIsometry))

def adjacentChannel
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (target source : Jacobi.Index k L) :
    CertificateDegreeAmbient n k L source →ₗ[ℝ]
      HarmonicDegreeRowChannelSpace n k L target :=
  if hupper : target.val + 1 = source.val then
    (upperAdjacentChannel hn k L target source hupper).toLinearMap
  else if hlower : source.val + 1 = target.val then
    (lowerAdjacentChannel hn k L target source hlower).toLinearMap
  else
    0

theorem upperAdjacentChannel_lowerAdjacentChannel_orthogonal
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (target high low : Jacobi.Index k L)
    (hhigh : target.val + 1 = high.val)
    (hlow : low.val + 1 = target.val)
    (p : CertificateDegreeAmbient n k L high)
    (q : CertificateDegreeAmbient n k L low) :
    ⟪upperAdjacentChannel hn k L target high hhigh p,
      lowerAdjacentChannel hn k L target low hlow q⟫_ℝ = 0 := by
  rcases target with ⟨t, ht⟩
  rcases high with ⟨a, ha⟩
  rcases low with ⟨b, hb⟩
  dsimp at hhigh hlow
  subst t
  subst a
  change
    ⟪coordinateDegreeTransport hn k L _ _,
      coordinateDegreeTransport hn k L _ _⟫_ℝ = 0
  rw [(coordinateDegreeTransport hn k L _).inner_map_map]
  exact upperChannelIsometry_lowerChannelIsometry_orthogonal
    hn (k + b)
    ((harmonicDegreeEuclideanEquiv n k L
      (by omega) ⟨b + 1 + 1, ha⟩).symm p)
    ((harmonicDegreeEuclideanEquiv n k L
      (by omega) ⟨b, hb⟩).symm q)

theorem lowerAdjacentChannel_upperAdjacentChannel_orthogonal
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (target low high : Jacobi.Index k L)
    (hlow : low.val + 1 = target.val)
    (hhigh : target.val + 1 = high.val)
    (p : CertificateDegreeAmbient n k L low)
    (q : CertificateDegreeAmbient n k L high) :
    ⟪lowerAdjacentChannel hn k L target low hlow p,
      upperAdjacentChannel hn k L target high hhigh q⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact upperAdjacentChannel_lowerAdjacentChannel_orthogonal
    hn k L target high low hhigh hlow q p

theorem adjacentChannel_inner
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (target source : Jacobi.Index k L)
    (hsource : SourceJacobiWeights.sourceChannelCoefficient
      n k L source target ≠ 0)
    (u v : CertificateDegreeAmbient n k L source) :
    ⟪adjacentChannel hn k L target source u,
      adjacentChannel hn k L target source v⟫_ℝ =
      ⟪u, v⟫_ℝ := by
  unfold adjacentChannel
  split <;> rename_i hupper
  · exact
      (upperAdjacentChannel hn k L target source hupper).inner_map_map
        u v
  · split <;> rename_i hlower
    · exact
        (lowerAdjacentChannel hn k L target source hlower).inner_map_map
          u v
    · exfalso
      apply hsource
      simp [SourceJacobiWeights.sourceChannelCoefficient,
        hupper, hlower]

theorem adjacentChannel_zero
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (target source : Jacobi.Index k L)
    (hzero : SourceJacobiWeights.sourceChannelCoefficient
      n k L source target = 0) :
    adjacentChannel hn k L target source = 0 := by
  unfold adjacentChannel
  split <;> rename_i hupper
  · exact False.elim
      ((SourceJacobiWeights.sourceChannelCoefficient_pos_of_adjacent
        hn source target (Or.inr hupper)).ne' hzero)
  · split <;> rename_i hlower
    · exact False.elim
        ((SourceJacobiWeights.sourceChannelCoefficient_pos_of_adjacent
          hn source target (Or.inl hlower)).ne' hzero)
    · rfl

theorem adjacentChannel_orthogonal
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (target source₁ source₂ : Jacobi.Index k L)
    (hne : source₁ ≠ source₂)
    (u : CertificateDegreeAmbient n k L source₁)
    (v : CertificateDegreeAmbient n k L source₂) :
    ⟪adjacentChannel hn k L target source₁ u,
      adjacentChannel hn k L target source₂ v⟫_ℝ = 0 := by
  unfold adjacentChannel
  split <;> rename_i hupper₁
  · split <;> rename_i hupper₂
    · exfalso
      apply hne
      apply Fin.ext
      omega
    · split <;> rename_i hlower₂
      · exact upperAdjacentChannel_lowerAdjacentChannel_orthogonal
          hn k L target source₁ source₂ hupper₁ hlower₂ u v
      · simp
  · split <;> rename_i hlower₁
    · split <;> rename_i hupper₂
      · exact lowerAdjacentChannel_upperAdjacentChannel_orthogonal
          hn k L target source₁ source₂ hlower₁ hupper₂ u v
      · split <;> rename_i hlower₂
        · exfalso
          apply hne
          apply Fin.ext
          omega
        · simp
    · simp

def sourceTangentPolynomial
    {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    (x : Euclidean n) (hx : ‖x‖ = 1)
    (u : CertificateFibre n k) :
    tangentHarmonicSubmodule n k x :=
  (tangentPolynomialEuclideanEquiv n k x
    (finrank_tangentHarmonicSubmodule hn k x hx)).symm u

theorem harmonicDegreeFibre_apply_eq
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (i : Jacobi.Index k L)
    (x : Euclidean n) (hx : ‖x‖ = 1)
    (u : CertificateFibre n k) :
    harmonicDegreeFibre hn k L i x u =
      harmonicDegreeEuclideanEquiv n k L (by omega) i
        (solidHarmonicAxisPolynomialIsometry hn k i.val x hx
          (sourceTangentPolynomial hn k x hx u)) := by
  rw [harmonicDegreeFibre_of_unit hn k L i x hx]
  rfl

theorem upperAdjacentChannel_axis_projection
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (target source : Jacobi.Index k L)
    (h : target.val + 1 = source.val)
    (x : Euclidean n) (hx : ‖x‖ = 1)
    (u : CertificateFibre n k) :
    (upperAdjacentChannel hn k L target source h).toLinearMap.adjoint
        (harmonicDegreeAxisTensor n k L target x
          (harmonicDegreeFibre hn k L target x u)) =
      Real.sqrt (Gegenbauer.alphaSq n k (k + target.val)) •
        harmonicDegreeFibre hn k L source x u := by
  let p := sourceTangentPolynomial hn k x hx u
  rw [harmonicDegreeFibre_apply_eq hn k L target x hx u,
    ← coordinateDegreeTransport_axis hn k L target x]
  rw [harmonicDegreeFibre_apply_eq hn k L source x hx u]
  change
    ((coordinateDegreeTransport hn k L target).comp
      (((upperChannelIsometry (show 0 < n by omega)
        (k + target.val)).comp
        (harmonicDegreeCast n (k + source.val)
          ((k + target.val) + 1) (by omega))).comp
          (harmonicDegreeEuclideanEquiv n k L
            (by omega) source).symm.toLinearIsometry)).toLinearMap.adjoint
        (coordinateDegreeTransport hn k L target
          (HarmonicSourceProjection.harmonicAxisTensor
            n (k + target.val) x
            (solidHarmonicAxisPolynomialIsometry
              hn k target.val x hx p))) =
      Real.sqrt (Gegenbauer.alphaSq n k (k + target.val)) •
        harmonicDegreeEuclideanEquiv n k L (by omega) source
          (solidHarmonicAxisPolynomialIsometry
            hn k source.val x hx p)
  rw [transportedIsometry_adjoint]
  change
    harmonicDegreeEuclideanEquiv n k L (by omega) source
      (((upperChannelIsometry (by omega : 0 < n)
          (k + target.val)).toLinearMap.comp
        (harmonicDegreeCast n (k + source.val)
          ((k + target.val) + 1) (by omega)).toLinearMap).adjoint
        (HarmonicSourceProjection.harmonicAxisTensor
          n (k + target.val) x
          (solidHarmonicAxisPolynomialIsometry
            hn k target.val x hx p))) = _
  rw [LinearMap.adjoint_comp]
  change
    harmonicDegreeEuclideanEquiv n k L (by omega) source
      ((harmonicDegreeCast n (k + source.val)
        ((k + target.val) + 1) (by omega)).toLinearMap.adjoint
        ((upperChannelIsometry (by omega : 0 < n)
          (k + target.val)).toLinearMap.adjoint
          (HarmonicSourceProjection.solidHarmonicSource
            hn k target.val x hx p))) = _
  rw [HarmonicSourceProjection.upperChannelIsometry_adjoint_solidHarmonicSource
    hn k target.val x hx p]
  rw [map_smul, harmonicDegreeCast_adjoint_apply, map_smul]
  congr 1
  congr 1
  apply Subtype.ext
  change
    (solidHarmonicAxisPolynomialIsometry
      hn k (target.val + 1) x hx p : MvPolynomial (Fin n) ℝ) =
      (solidHarmonicAxisPolynomialIsometry
        hn k source.val x hx p : MvPolynomial (Fin n) ℝ)
  rw [← h]

theorem lowerAdjacentChannel_axis_projection
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (target source : Jacobi.Index k L)
    (h : source.val + 1 = target.val)
    (x : Euclidean n) (hx : ‖x‖ = 1)
    (u : CertificateFibre n k) :
    (lowerAdjacentChannel hn k L target source h).toLinearMap.adjoint
        (harmonicDegreeAxisTensor n k L target x
          (harmonicDegreeFibre hn k L target x u)) =
      Real.sqrt (Gegenbauer.betaSq n k (k + target.val)) •
        harmonicDegreeFibre hn k L source x u := by
  let p := sourceTangentPolynomial hn k x hx u
  rw [harmonicDegreeFibre_apply_eq hn k L target x hx u,
    ← coordinateDegreeTransport_axis hn k L target x]
  rw [harmonicDegreeFibre_apply_eq hn k L source x hx u]
  change
    ((coordinateDegreeTransport hn k L target).comp
      (((coordinateHarmonicDegreeCast n
        ((k + source.val) + 1) (k + target.val)
          (by omega)).comp
        (lowerChannelIsometry hn (k + source.val))).comp
          (harmonicDegreeEuclideanEquiv n k L
            (by omega) source).symm.toLinearIsometry)).toLinearMap.adjoint
        (coordinateDegreeTransport hn k L target
          (HarmonicSourceProjection.harmonicAxisTensor
            n (k + target.val) x
            (solidHarmonicAxisPolynomialIsometry
              hn k target.val x hx p))) =
      Real.sqrt (Gegenbauer.betaSq n k (k + target.val)) •
        harmonicDegreeEuclideanEquiv n k L (by omega) source
          (solidHarmonicAxisPolynomialIsometry
            hn k source.val x hx p)
  rw [transportedIsometry_adjoint]
  change
    harmonicDegreeEuclideanEquiv n k L (by omega) source
      (((coordinateHarmonicDegreeCast n
          ((k + source.val) + 1) (k + target.val)
            (by omega)).toLinearMap.comp
        (lowerChannelIsometry hn
          (k + source.val)).toLinearMap).adjoint
        (HarmonicSourceProjection.harmonicAxisTensor
          n (k + target.val) x
          (solidHarmonicAxisPolynomialIsometry
            hn k target.val x hx p))) = _
  rw [LinearMap.adjoint_comp]
  change
    harmonicDegreeEuclideanEquiv n k L (by omega) source
      ((lowerChannelIsometry hn (k + source.val)).toLinearMap.adjoint
        ((coordinateHarmonicDegreeCast n
          ((k + source.val) + 1) (k + target.val)
            (by omega)).toLinearMap.adjoint
          (HarmonicSourceProjection.harmonicAxisTensor
            n (k + target.val) x
            (solidHarmonicAxisPolynomialIsometry
              hn k target.val x hx p)))) = _
  rw [coordinateHarmonicDegreeCast_adjoint_apply,
    coordinateHarmonicDegreeCast_axis]
  have hpoly :
      harmonicDegreeCast n (k + target.val)
        ((k + source.val) + 1) (by omega)
        (solidHarmonicAxisPolynomialIsometry
          hn k target.val x hx p) =
        solidHarmonicAxisPolynomialIsometry
          hn k (source.val + 1) x hx p := by
    apply Subtype.ext
    change
      (solidHarmonicAxisPolynomialIsometry
        hn k target.val x hx p : MvPolynomial (Fin n) ℝ) =
      (solidHarmonicAxisPolynomialIsometry
        hn k (source.val + 1) x hx p : MvPolynomial (Fin n) ℝ)
    rw [h]
  rw [hpoly]
  change
    harmonicDegreeEuclideanEquiv n k L (by omega) source
      ((lowerChannelIsometry hn (k + source.val)).toLinearMap.adjoint
        (HarmonicSourceProjection.solidHarmonicSource
          hn k (source.val + 1) x hx p)) = _
  rw [HarmonicSourceProjection.lowerChannelIsometry_adjoint_solidHarmonicSource
    hn k source.val x hx p]
  rw [map_smul, h]

theorem adjacentChannel_axis_projection
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (x : Euclidean n) (hx : x ∈ unitSphere n)
    (target source : Jacobi.Index k L)
    (u : CertificateFibre n k) :
    (adjacentChannel hn k L target source).adjoint
        (harmonicDegreeAxisTensor n k L target x
          (harmonicDegreeFibre hn k L target x u)) =
      Real.sqrt
          (SourceJacobiWeights.sourceChannelCoefficient
            n k L source target) •
        harmonicDegreeFibre hn k L source x u := by
  change ‖x‖ = 1 at hx
  by_cases hupper : target.val + 1 = source.val
  · have hcoefficient :
        SourceJacobiWeights.sourceChannelCoefficient
          n k L source target =
          Gegenbauer.alphaSq n k (k + target.val) := by
      simp [SourceJacobiWeights.sourceChannelCoefficient, hupper]
    rw [hcoefficient]
    have hadjacent :
        adjacentChannel hn k L target source =
          (upperAdjacentChannel hn k L target source hupper).toLinearMap := by
      simp only [adjacentChannel, dite_eq_left hupper]
    rw [hadjacent]
    exact upperAdjacentChannel_axis_projection
      hn k L target source hupper x hx u
  · by_cases hlower : source.val + 1 = target.val
    · have hcoefficient :
          SourceJacobiWeights.sourceChannelCoefficient
            n k L source target =
            Gegenbauer.betaSq n k (k + target.val) := by
        simp [SourceJacobiWeights.sourceChannelCoefficient,
          hupper, hlower]
      rw [hcoefficient]
      have hadjacent :
          adjacentChannel hn k L target source =
            (lowerAdjacentChannel hn k L target source hlower).toLinearMap := by
        simp only [adjacentChannel, dite_eq_right hupper, dite_eq_left hlower]
      rw [hadjacent]
      exact lowerAdjacentChannel_axis_projection
        hn k L target source hlower x hx u
    · simp [adjacentChannel,
        SourceJacobiWeights.sourceChannelCoefficient,
        hupper, hlower]

def actualSourceAdjacentChannelData
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ) :
    SourceAdjacentChannelData n k L (harmonicDegreeFibre hn k L) where
  channel := adjacentChannel hn k L
  channel_inner := by
    intro target source hnonzero u v
    exact adjacentChannel_inner hn k L target source hnonzero u v
  channel_zero := by
    intro target source hzero
    exact adjacentChannel_zero hn k L target source hzero
  channel_orthogonal := by
    intro target source₁ source₂ hne u v
    exact adjacentChannel_orthogonal
      hn k L target source₁ source₂ hne u v
  axis_projection := by
    intro x hx target source u
    exact adjacentChannel_axis_projection
      hn k L x hx target source u

end HarmonicAdjacentChannelTransport

end

theorem sphericalCode_bound_of_actual_harmonic_channels
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L)
    {s : ℝ} (hs : s ≤ 1)
    (hgap : s < SpherePacking.Jacobi.topEigenvalue n k L)
    (C : SpherePacking.SphericalCode n s) :
    (C.points.card : ℝ) ≤
      ((1 - s) /
        (SpherePacking.Jacobi.topEigenvalue n k L - s)) *
        ((SpherePacking.truncatedHarmonicDimension n k L : ℝ) /
          (SpherePacking.Gegenbauer.fibreDimension n k : ℝ)) := by
  exact
    SpherePacking.HarmonicCoordinateChannels.sphericalCode_bound_of_sourceSpectralRow
      hn hkl.le
      (SpherePacking.harmonicDegreeFibre hn k L)
      (SpherePacking.HarmonicCoordinateChannels.sourceSpectralRowDataOfAdjacent
        hn hkl (SpherePacking.harmonicDegreeFibre hn k L)
        (SpherePacking.HarmonicAdjacentChannelTransport.actualSourceAdjacentChannelData
          hn k L))
      hs hgap C

end SpherePacking
