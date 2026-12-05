import MinimumOverlap.Variance
import MinimumOverlap.Smoothing
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Set
namespace MinimumOverlap
noncomputable section

private theorem unit_integral (g : ℝ → ℝ) :
    (∫ x, g x ∂phaseMeasure) = ∫ x in (0:ℝ)..1, g x := by
  rw [phaseMeasure,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]

private def centeredLp (X : ℝ → ℝ) (hx : MemLp X 2 phaseMeasure) : Lp ℝ 2 phaseMeasure :=
  (hx.sub (memLp_const (∫ s, X s ∂phaseMeasure))).toLp _

private theorem centered_ae (X : ℝ → ℝ) (hx : MemLp X 2 phaseMeasure) :
    (centeredLp X hx : ℝ → ℝ) =ᵐ[phaseMeasure] (fun u => X u - ∫ s, X s ∂phaseMeasure) :=
  MemLp.coeFn_toLp _

private theorem centered_norm (X : ℝ → ℝ) (hx : MemLp X 2 phaseMeasure) :
    ‖centeredLp X hx‖ ^2 = variance X phaseMeasure := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,variance_eq_integral hx.aemeasurable]
  apply integral_congr_ae; filter_upwards [centered_ae X hx] with u hu
  rw [real_inner_self_eq_norm_sq,hu,Real.norm_eq_abs,sq_abs]

private theorem closed_memLp {X : ℝ → ℝ} (hc : AbsolutelyContinuousOnInterval X 0 1) :
    MemLp X 2 phaseMeasure := by
  have h : ContinuousOn X (Icc 0 1) := by simpa [uIcc_of_le zero_le_one] using hc.continuousOn
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  apply memLp_of_bounded (a := -K) (b := K) _ (h.aestronglyMeasurable measurableSet_Icc)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with x hx using abs_le.mp (hK x hx)

/-- The standard deviation of a sum of centered closed primitives is at most
one over `sqrt 48` times the sum of their individual spin deficits. -/
theorem primitive_sum_bound {n : ℕ} (X : Fin n → ℝ → ℝ) (B : Fin n → ℝ)
    (hB : ∀ i, |B i| ≤ 1) (hc : ∀ i, AbsolutelyContinuousOnInterval (X i) 0 1)
    (hcl : ∀ i, X i 0 = X i 1)
    (hd : ∀ i, ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → -(1+B i) ≤ deriv (X i) x ∧ deriv (X i) x ≤ 1-B i) :
    Real.sqrt 48 * Real.sqrt (variance (fun u => ∑ i, X i u) phaseMeasure) ≤ ∑ i, (1-B i^2) := by
  let S := fun u => ∑ i, X i u
  have hi (i) := closed_memLp (hc i)
  have hS : MemLp S 2 phaseMeasure := memLp_finsetSum _ (fun i _ => hi i)
  have hb (i : Fin n) : Real.sqrt 48 * ‖centeredLp (X i) (hi i)‖ ≤ 1-B i^2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hB i)
    have hp := periodic_variance (a := 1+B i) (b := 1-B i) (by linarith) (by linarith) (by linarith) (hc i) (hcl i) (hd i)
    have hvar := centered_norm (X i) (hi i)
    rw [variance_eq_sub (hi i)] at hvar
    simp only [Pi.pow_apply,unit_integral] at hvar
    have H : (1+B i)*(1-B i)/(1+B i+(1-B i)) = (1-B i^2)/2 := by ring_nf
    rw [H] at hp
    have hn : 0 ≤ 1-B i^2 := by nlinarith [mul_nonneg (show 0 ≤ 1+B i by linarith) (sub_nonneg.mpr hu)]
    apply le_of_pow_le_pow_left₀ (n := 2) (by omega) hn
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    nlinarith only [hp,hvar]
  have hvec : centeredLp S hS = ∑ i, centeredLp (X i) (hi i) := by
    apply Lp.ext
    have he : ∀ᵐ u ∂phaseMeasure, ∀ i : Fin n, centeredLp (X i) (hi i) u = X i u - ∫ v, X i v ∂phaseMeasure := ae_all_iff.mpr (fun i => centered_ae _ _)
    filter_upwards [centered_ae S hS,Lp.coeFn_fun_finsetSum Finset.univ (fun i => centeredLp (X i) (hi i)),he] with u h1 h2 h3
    rw [h1,h2]; simp_rw [h3]; rw [Finset.sum_sub_distrib]
    dsimp [S]; rw [integral_finsetSum _ (fun i _ => (hi i).integrable (by norm_num))]
  change Real.sqrt 48 * Real.sqrt (variance S phaseMeasure) ≤ _
  rw [← centered_norm S hS,Real.sqrt_sq (norm_nonneg _),hvec]
  calc
    _ ≤ Real.sqrt 48 * ∑ i, ‖centeredLp (X i) (hi i)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.sqrt_nonneg _)
    _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => hb i)

end
end MinimumOverlap
