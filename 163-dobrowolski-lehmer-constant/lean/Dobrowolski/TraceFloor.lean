import Dobrowolski.TraceCovolume
import Dobrowolski.OrderDiscriminant
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace Dobrowolski.TraceLattice

open NumberField NumberField.mixedEmbedding Module Real MeasureTheory Metric
open scoped ENNReal NNReal Classical

variable (K : Type*) [Field K] [NumberField K]

/-- The fully explicit Blichfeldt floor for the field discriminant. The
contribution of each real embedding is retained in q. -/
theorem blichfeldt_discriminant_floor (r : Finset (K →ₐ[ℚ] ℂ))
    (hr : ∀ σ ∈ r, ∀ x : 𝓞 K, (σ (x:K)).im = 0) :
    let m : ℝ := Module.finrank ℚ K
    let q := max m ((1725/1000:ℝ)*r.card-(340/1000:ℝ)*(m-r.card))
    m*(1+log π+log (q/m))-(2+3*log (m+1)+2*log 41) ≤ log |(NumberField.discr K:ℝ)| := by
  let m := Module.finrank ℚ K
  let q := max (m:ℝ) ((1725/1000:ℝ)*r.card-(340/1000:ℝ)*(m-r.card))
  have hm : 0 < (m:ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hq : 0 < q := hm.trans_le (le_max_left ..)
  have hΓ := Real.Gamma_pos_of_pos (show 0 < (m:ℝ)/2+1 by linarith)
  have hunit : volume.real (ball (0:euclidean.mixedSpace K) 1) =
      (Real.sqrt π)^m/Gamma ((m:ℝ)/2+1) := by
    simp only [Measure.real,InnerProductSpace.volume_ball,euclidean.finrank,ENNReal.ofReal_one,
      one_pow,one_mul]
    exact ENNReal.toReal_ofReal (div_nonneg (by positivity) hΓ.le)
  have he := colored_trace_discriminant K r hr
  rw [AlgHom.card] at he
  change ENNReal.ofReal (volume.real (ball (0:euclidean.mixedSpace K) 1)*
    (Real.sqrt q/Real.sqrt 2)^m/(1+(m:ℝ)/2)) ≤ 41*(NNReal.sqrt ‖NumberField.discr K‖₊ : ℝ≥0∞) at he
  rw [hunit] at he
  have ht := (ENNReal.toReal_mono (by finiteness) he)
  have hp : 0 < (Real.sqrt π)^m/Gamma ((m:ℝ)/2+1)*(Real.sqrt q/Real.sqrt 2)^m/(1+(m:ℝ)/2) := by positivity
  simp only [ENNReal.toReal_ofReal hp.le,ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.coe_toReal,
    Real.coe_sqrt,coe_nnnorm,Int.norm_eq_abs] at ht
  have hd : (0:ℝ) < |(NumberField.discr K:ℝ)| :=
    abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K)
  have hl := log_le_log hp ht
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div (by positivity) hΓ.ne',log_pow,log_pow,log_div (by positivity) (by positivity),
    log_sqrt pi_pos.le,log_sqrt hq.le,log_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hl
  change _ ≤ log (41*Real.sqrt |(NumberField.discr K:ℝ)|) at hl
  rw [log_mul (by norm_num) (Real.sqrt_pos.mpr hd).ne',log_sqrt hd.le] at hl
  have hg := log_gamma_half_dimension (by exact_mod_cast hm : 0<m)
  dsimp only at hg
  rw [log_div hm.ne' (by norm_num)] at hg
  have hlog := log_le_log (by linarith : 0 < 1+(m:ℝ)/2) (by linarith : 1+(m:ℝ)/2 ≤ m+1)
  change m*(1+log π+log (q/m))-(2+3*log (m+1:ℝ)+2*log 41) ≤ _
  rw [log_div hq.ne' hm.ne']
  linarith only [hl,hg,hlog]

end Dobrowolski.TraceLattice
