import Dobrowolski.Spherical.Ball
import Dobrowolski.TraceFloor

namespace Dobrowolski.TraceLattice

open NumberField NumberField.mixedEmbedding Module Real MeasureTheory ZSpan Finset Metric
open scoped ENNReal NNReal Classical

variable (K : Type*) [Field K] [NumberField K]

/-- Covolume of the actual scaled integer lattice using a finite spherical-code cap. -/
theorem sphere_trace_volume (r : Finset (K →ₐ[ℚ] ℂ))
    (hr : ∀ σ ∈ r, ∀ x : 𝓞 K, (σ (x:K)).im = 0)
    (s : ℝ) (hsone : s < 1) (A : ℕ)
    (hc : ∀ C : SpherePacking.SphericalCode (finrank ℚ K+1) s, C.points.card ≤ A) :
    let m : ℝ := Fintype.card (K →ₐ[ℚ] ℂ)
    let q := max m ((1725/1000:ℝ)*r.card-(340/1000:ℝ)*(m-r.card))
    let R := sqrt (q/(2*(1-s)))
    volume (closedBall (0:euclidean.mixedSpace K) R) ≤
      (41:ℝ≥0∞)*A*(NNReal.sqrt ‖NumberField.discr K‖₊ : ℝ≥0∞) := by
  let G := (integerMap K).range
  let E := euclidean.mixedSpace K
  let f : 𝓞 K ≃+ G := AddEquiv.ofBijective (integerMap K).rangeRestrict
    ⟨fun _ _ h => integerMap_injective K (congrArg Subtype.val h),(integerMap K).rangeRestrict_surjective⟩
  let m : ℝ := Fintype.card (K →ₐ[ℚ] ℂ)
  let q := max m ((1725/1000:ℝ)*r.card-(340/1000:ℝ)*(m-r.card))
  have hm : 0 < m := by dsimp [m]; rw [AlgHom.card]; exact_mod_cast Module.finrank_pos
  have hq : 0 < q := hm.trans_le (le_max_left ..)
  have : Countable (𝓞 K) := (RingOfIntegers.basis K).equivFun.injective.countable
  have := Countable.of_equiv (𝓞 K) f.toEquiv
  obtain ⟨e,he,hs,hw⟩ := TraceLength.exceptional_set (𝓞 K)
  let exc := e.map f.toEquiv.toEmbedding
  have hsym (g : G) (hg : g ∈ exc) : -g ∈ exc := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hg
    exact mem_map.mpr ⟨-a,hs a ha,map_neg f a⟩
  have hsep (g : G) (hg : g ≠ 0) (hn : g ∉ exc) : Real.sqrt q ≤ ‖(g:E)‖ := by
    obtain ⟨a,rfl⟩ := f.surjective g
    have hn' : a ∉ e := fun ha => hn (mem_map.mpr ⟨a,ha,rfl⟩)
    have ha : a ≠ 0 := fun h => hg (by simp [h])
    have hh := TraceLength.trace_length a ha (hw a hn') r (fun σ hσ => hr σ hσ a)
    apply (Real.sqrt_le_iff).mpr
    exact ⟨norm_nonneg _, (embed_length K (a:K)).symm ▸ hh⟩
  have hF : IsAddFundamentalDomain G (fundamentalDomain (scaledBasis K)) volume := by
    let S := (Submodule.span ℤ (Set.range (scaledBasis K))).toAddSubgroup
    have H (H' : AddSubgroup E) (heq : S = H') : IsAddFundamentalDomain H' (fundamentalDomain (scaledBasis K)) volume := by
      subst H'
      exact ZSpan.isAddFundamentalDomain (scaledBasis K) volume
    exact H G (span_scaled K)
  let R := sqrt (q/(2*(1-s)))
  have ht : 0 < 2*(1-s) := by linarith
  have hR : 0 < R := sqrt_pos.mpr (div_pos hq ht)
  have heq : 2*R^2*(1-s)=(sqrt q)^2 := by
    rw [sq_sqrt hq.le]; dsimp [R]; rw [sq_sqrt (div_pos hq ht).le]; field_simp [(sub_pos.mpr hsone).ne']
  have hpack := Spherical.ball_volume_of_codes G hF exc hsym A (sqrt_pos.mpr hq) hR heq hsep
    (by change ∀ C : SpherePacking.SphericalCode (finrank ℝ (euclidean.mixedSpace K)+1) s, _; rw [euclidean.finrank]; exact hc)
  rw [scaled_covolume] at hpack
  apply hpack.trans
  apply mul_le_mul_left
  have hcard : exc.card+1≤41 := by dsimp [exc]; rw [card_map]; omega
  exact_mod_cast Nat.mul_le_mul_right A hcard

/-- The finite-dimensional spherical improvement in log-discriminant form. -/
theorem spherical_discriminant_floor (r : Finset (K →ₐ[ℚ] ℂ))
    (hr : ∀ σ ∈ r, ∀ x : 𝓞 K, (σ (x:K)).im = 0)
    (s : ℝ) (hs : s < 1) (A : ℕ) (hA : 0 < A)
    (hc : ∀ C : SpherePacking.SphericalCode (finrank ℚ K+1) s, C.points.card ≤ A) :
    let m : ℝ := finrank ℚ K
    let q := max m ((1725/1000:ℝ)*r.card-(340/1000:ℝ)*(m-r.card))
    m*(1+log π+log (q/m)-log (1-s))-
      (2+log (m+1)+2*log 41+2*log A) ≤ log |(NumberField.discr K:ℝ)| := by
  let m := finrank ℚ K
  let q := max (m:ℝ) ((1725/1000:ℝ)*r.card-(340/1000:ℝ)*(m-r.card))
  have hm : 0 < (m:ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hq : 0 < q := hm.trans_le (le_max_left ..)
  have hΓ := Real.Gamma_pos_of_pos (show 0 < (m:ℝ)/2+1 by linarith)
  have h₁ : 0 < 1-s := by linarith
  have h₂ : 0 < 2*(1-s) := by linarith
  have hR := sqrt_pos.mpr (div_pos hq h₂)
  have he := sphere_trace_volume K r hr s hs A hc
  rw [AlgHom.card] at he
  change volume (closedBall (0:euclidean.mixedSpace K) (sqrt (q/(2*(1-s))))) ≤ _ at he
  rw [InnerProductSpace.volume_closedBall,euclidean.finrank] at he
  have H := ENNReal.toReal_mono (by finiteness) he
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hR.le,
    ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast,ENNReal.coe_toReal,Real.coe_sqrt,coe_nnnorm,Int.norm_eq_abs] at H
  have hd : (0:ℝ) < |(NumberField.discr K:ℝ)| :=
    abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K)
  have hAr : 0 < (A:ℝ) := by exact_mod_cast hA
  change (sqrt (q/(2*(1-s))))^m*(ENNReal.ofReal ((sqrt π)^m/Gamma ((m:ℝ)/2+1))).toReal ≤ _ at H
  rw [ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (sqrt_nonneg π) m) hΓ.le)] at H
  change (sqrt (q/(2*(1-s))))^m*((sqrt π)^m/Gamma ((m:ℝ)/2+1)) ≤ 41*(A:ℝ)*sqrt |(NumberField.discr K:ℝ)| at H
  have hl := log_le_log (by positivity) H
  rw [log_mul (pow_pos hR _).ne' (by positivity),log_pow,log_sqrt (div_pos hq h₂).le,
    log_div hq.ne' h₂.ne',log_mul (by norm_num) h₁.ne',
    log_div (by positivity) hΓ.ne',log_pow,log_sqrt pi_pos.le,
    log_mul (by positivity) (sqrt_pos.mpr hd).ne',log_mul (by norm_num) hAr.ne',log_sqrt hd.le] at hl
  have hg := log_gamma_half_dimension (by exact_mod_cast hm : 0 < m)
  dsimp only at hg
  rw [log_div hm.ne' (by norm_num)] at hg
  change m*(1+log π+log (q/m)-log (1-s))-(2+log (m+1:ℝ)+2*log 41+2*log A) ≤ _
  rw [log_div hq.ne' hm.ne']
  linarith only [hl,hg]

end Dobrowolski.TraceLattice
