import Dobrowolski.TraceFieldFloor

namespace Dobrowolski.TraceLattice

open NumberField NumberField.mixedEmbedding Module Real MeasureTheory Metric ZSpan
open scoped ENNReal NNReal Classical

variable (K : Type*) [Field K] [NumberField K]

private theorem ordinary_covolume :
    let m := Module.finrank ℚ K
    ENNReal.ofReal (volume.real (ball (0:euclidean.mixedSpace K) 1)*
      (Real.sqrt m/Real.sqrt 2)^m/(1+(m:ℝ)/2)) ≤ (NNReal.sqrt ‖NumberField.discr K‖₊:ℝ≥0∞) := by
  let m := Module.finrank ℚ K
  let E := euclidean.mixedSpace K
  let G := (integerMap K).range
  let f : 𝓞 K ≃+ G := AddEquiv.ofBijective (integerMap K).rangeRestrict
    ⟨fun _ _ h => integerMap_injective K (congrArg Subtype.val h),(integerMap K).rangeRestrict_surjective⟩
  have : Countable (𝓞 K) := (RingOfIntegers.basis K).equivFun.injective.countable
  have := Countable.of_equiv (𝓞 K) f.toEquiv
  have hm : 0 < (m:ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hsep (g : G) (hg : g≠0) (_ : g ∉ (∅ : Finset G)) : Real.sqrt m ≤ ‖(g:E)‖ := by
    obtain ⟨x,rfl⟩ := f.surjective g
    have hh := TraceLength.integer_length x (fun he => hg (by simp [he]))
    rw [AlgHom.card] at hh
    exact (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, (embed_length K (x:K)).symm ▸ hh⟩
  have hF : IsAddFundamentalDomain G (fundamentalDomain (scaledBasis K)) volume := by
    let S := (Submodule.span ℤ (Set.range (scaledBasis K))).toAddSubgroup
    have H (H' : AddSubgroup E) (heq : S=H') : IsAddFundamentalDomain H' (fundamentalDomain (scaledBasis K)) volume := by
      subst H'
      exact ZSpan.isAddFundamentalDomain (scaledBasis K) volume
    exact H G (span_scaled K)
  have h := blichfeldt_covolume G hF ∅ (by simp) (Real.sqrt_pos.mpr hm) hsep
  simpa only [euclidean.finrank,scaled_covolume,Finset.card_empty,Nat.cast_zero,zero_add,ENNReal.ofReal_one,one_mul] using h

/-- Blichfeldt in the full number field, retaining the ordinary finite
degree discriminant correction. -/
theorem ordinary_field_floor (h4 : 4 ≤ Module.finrank ℚ K) :
    let m : ℝ := Module.finrank ℚ K
    m*(1+log π)-(2+3*log m) ≤ log |(NumberField.discr K:ℝ)| := by
  let m := Module.finrank ℚ K
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast h4
  have hm : 0 < (m:ℝ) := by linarith
  have hΓ := Real.Gamma_pos_of_pos (show 0 < (m:ℝ)/2+1 by linarith)
  have hunit : volume.real (ball (0:euclidean.mixedSpace K) 1) =
      (Real.sqrt π)^m/Gamma ((m:ℝ)/2+1) := by
    simp only [Measure.real,InnerProductSpace.volume_ball,euclidean.finrank,ENNReal.ofReal_one,one_pow,one_mul]
    exact ENNReal.toReal_ofReal (div_nonneg (by positivity) hΓ.le)
  have he := ordinary_covolume K
  dsimp only at he
  rw [hunit] at he
  have ht := ENNReal.toReal_mono (by finiteness) he
  have hp : 0 < (Real.sqrt π)^m/Gamma ((m:ℝ)/2+1)*(Real.sqrt m/Real.sqrt 2)^m/(1+(m:ℝ)/2) := by positivity
  change (ENNReal.ofReal ((Real.sqrt π)^m/Gamma ((m:ℝ)/2+1)*(Real.sqrt m/Real.sqrt 2)^m/(1+(m:ℝ)/2))).toReal ≤ (NNReal.sqrt ‖NumberField.discr K‖₊ : ℝ≥0∞).toReal at ht
  simp only [ENNReal.toReal_ofReal hp.le,ENNReal.coe_toReal,Real.coe_sqrt,coe_nnnorm,Int.norm_eq_abs] at ht
  have hd : (0:ℝ) < |(NumberField.discr K:ℝ)| := abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K)
  have hl := log_le_log hp ht
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div (by positivity) hΓ.ne',log_pow,log_pow,log_div (by positivity) (by positivity),
    log_sqrt pi_pos.le,log_sqrt hm.le,log_sqrt (by norm_num : (0:ℝ) ≤ 2),log_sqrt hd.le] at hl
  have hg := log_gamma_half_dimension (by exact_mod_cast hm : 0 < m)
  dsimp only at hg
  rw [log_div hm.ne' (by norm_num)] at hg
  have hh : ((m:ℝ)+1)*(1+m/2)^2 ≤ (m:ℝ)^3 := by
    have ha : (m:ℝ)+1 ≤ 5/4*m := by linarith
    have hb : 1+(m:ℝ)/2 ≤ 3/4*m := by linarith
    have H := mul_le_mul ha (pow_le_pow_left₀ (by positivity) hb 2) (sq_nonneg _) (by positivity)
    nlinarith only [H,pow_nonneg hm.le 3]
  have hlog := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hlog
  change m*(1+log π)-(2+3*log m) ≤ _
  linarith only [hl,hg,hlog]

end Dobrowolski.TraceLattice
