import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Dobrowolski.TraceLength

namespace Dobrowolski.TraceLattice

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module
open MeasureTheory MeasureTheory.Measure ZSpan Finset
open scoped Classical ENNReal NNReal

variable (K : Type*) [Field K] [NumberField K]

/-- Scale both coordinates at a complex place by the square root of two. -/
noncomputable def scale : mixedSpace K ≃ₗ[ℝ] mixedSpace K :=
  (LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.smulOfUnit
    (Units.mk0 (Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num)).ne'))

private theorem det_scale : LinearMap.det (scale K : mixedSpace K →ₗ[ℝ] mixedSpace K) =
    (2:ℝ)^nrComplexPlaces K := by
  classical
  let V := {w : InfinitePlace K // IsReal w} → ℝ
  let W := {w : InfinitePlace K // IsComplex w} → ℂ
  change LinearMap.det ((1 : V →ₗ[ℝ] V).prodMap ((Real.sqrt 2) • (1 : W →ₗ[ℝ] W))) = _
  rw [LinearMap.det_prodMap,LinearMap.det_smul,map_one,map_one,one_mul,mul_one]
  rw [show Module.finrank ℝ W = 2*nrComplexPlaces K by
    simp [W,Module.finrank_pi_fintype,Complex.finrank_real_complex,nrComplexPlaces,mul_comm]]
  rw [pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- The basis of the ring of integers in the scaled Euclidean embedding. -/
noncomputable def scaledBasis :=
  ((latticeBasis K).map (scale K)).map (euclidean.toMixed K).symm.toLinearEquiv

theorem scaled_covolume :
    volume (fundamentalDomain (K := ℝ) (E := euclidean.mixedSpace K) (scaledBasis K)) = (NNReal.sqrt ‖NumberField.discr K‖₊ : ℝ≥0∞) := by
  classical
  let F := fundamentalDomain ((latticeBasis K).map (scale K))
  have hF : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet _
  have he : fundamentalDomain (scaledBasis K) = (euclidean.toMixed K) ⁻¹' F := by
    rw [scaledBasis,← ZSpan.map_fundamentalDomain]
    exact (euclidean.toMixed K).toEquiv.image_symm_eq_preimage _
  rw [he,(euclidean.volumePreserving_toMixed K).measure_preimage hF.nullMeasurableSet]
  dsimp only [F]
  rw [← ZSpan.map_fundamentalDomain]
  change volume ((scale K : mixedSpace K →ₗ[ℝ] mixedSpace K) '' _) = _
  rw [volume.addHaar_image_linearMap,det_scale,abs_of_nonneg (by positivity),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),volume_fundamentalDomain_latticeBasis,
    ← mul_assoc,← mul_pow]
  norm_num [ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp : (2:ℝ≥0∞) ≠ ⊤)]

/-- The Euclidean realization of an element of the number field. -/
noncomputable def embed (x : K) : euclidean.mixedSpace K :=
  (euclidean.toMixed K).symm (scale K (mixedEmbedding K x))

theorem embed_length (x : K) : ‖embed K x‖^2 = ∑ σ : K →ₐ[ℚ] ℂ, ‖σ x‖^2 := by
  classical
  have hemb : (∑ σ : K →ₐ[ℚ] ℂ, ‖σ x‖^2) = ∑ σ : K →+* ℂ, ‖σ x‖^2 :=
    ((RingHom.equivRatAlgHom K ℂ).sum_comp (fun σ => ‖σ x‖^2)).symm
  have hsum : (∑ σ : K →+* ℂ, ‖σ x‖^2) = ∑ w : InfinitePlace K, (mult w:ℝ)*(w x)^2 := by
    rw [← univ.sum_fiberwise (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
    apply sum_congr rfl
    intro w _
    have hσ (σ : K →+* ℂ) (hσ : InfinitePlace.mk σ = w) : ‖σ x‖ = w x := by rw [← hσ]; rfl
    calc _ = ∑ _σ ∈ univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = w), (w x)^2 := by
               apply sum_congr rfl
               intro σ h
               rw [hσ σ (mem_filter.mp h).2]
         _ = _ := by simp [card_filter_mk_eq]
  rw [hemb,hsum,InfinitePlace.sum_eq_sum_add_sum,WithLp.prod_norm_sq_eq_of_L2,
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  change (∑ w : {w : InfinitePlace K // IsReal w}, ‖embedding_of_isReal w.2 x‖^2) +
      (∑ w : {w : InfinitePlace K // IsComplex w}, ‖Real.sqrt 2 • w.1.embedding x‖^2) = _
  simp only [norm_embedding_of_isReal,_root_.norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),norm_embedding_eq,mult_isReal,mult_isComplex,
    Nat.cast_one,Nat.cast_ofNat,one_mul]

end Dobrowolski.TraceLattice
