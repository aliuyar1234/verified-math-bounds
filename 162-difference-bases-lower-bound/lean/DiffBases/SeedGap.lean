import DiffBases.SeedState
import DiffBases.SeedPairs
import DiffBases.KernelCurvature
import DiffBases.InnerWindow

open MeasureTheory Set Real

namespace DiffBases.Certificate

/-- Rescaling a physical seed gives the clipped-loss estimate in the
coordinates used by the replay, with the original second moment retained. -/
theorem scaled_seed_loss {μ : Measure ℝ} {r p : ℝ} (S : SeedState μ r p) (hr : 0 < r) :
    let x := S.relativeVariance
    max (x/2) (2*x-4*x*sqrt x-x^2) ≤
      ∫ z : ℝ×ℝ, min 1 (((z.1-z.2)/r)^2) ∂S.law.prod S.law := by
  let f (z : ℝ) := z/r
  have hf : Measurable f := measurable_id.div_const r
  let σ := S.law.map f
  let : IsProbabilityMeasure S.law := S.probability
  let : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hs : ∀ᵐ y ∂σ, |y| ≤ 1 := (ae_map_iff hf.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
    (S.seed_support.mono fun y hy ↦ by change |y/r| ≤ 1; rw [abs_div,abs_of_pos hr]; exact (div_le_one hr).mpr hy)
  have hmean : (∫ y, y ∂σ)=0 := by
    change (∫ y, y ∂S.law.map f)=0
    rw [integral_map hf.aemeasurable (by fun_prop)]
    simp [f,integral_div,S.centered]
  have hv : (∫ y, y^2 ∂σ) = S.relativeVariance := by
    change (∫ y, y^2 ∂S.law.map f)=_
    rw [integral_map hf.aemeasurable (by fun_prop)]
    simp only [f,div_pow,integral_div,S.relative_eq,S.variance_eq]
  have H := seed_pair_loss σ hs hmean
  dsimp only at H
  rw [hv] at H
  change _ ≤ ∫ z : ℝ×ℝ, min 1 ((z.1-z.2)^2) ∂(S.law.map f).prod (S.law.map f) at H
  rw [Measure.map_prod_map _ _ hf hf,integral_map (hf.prodMap hf).aemeasurable (by fun_prop)] at H
  simpa only [Prod.map_fst,Prod.map_snd,f,← sub_div] using H

/-- The gap spent on two seed samples is at least their clipped loss minus
the curvature cost of the same pair. -/
theorem seed_quintic_gap {μ : Measure ℝ} {r p L : ℝ} (S : SeedState μ r p)
    (hr : 0 < r) (hL : 0 < L) (hs : 2*r ≤ L/2) :
    let x := S.relativeVariance
    let K := decode 3509148623108410
    max (x/2) (2*x-4*x*sqrt x-x^2)-2*K*S.variance ≤
      ∫ z : ℝ×ℝ, quinticKernel (z.1-z.2)-circleWindow L r (z.1:AddCircle L) z.2 ∂S.law.prod S.law := by
  let K := decode 3509148623108410
  let ν := S.law
  let : IsProbabilityMeasure ν := S.probability
  let Q (z : ℝ×ℝ) := (z.1-z.2)^2
  let C (z : ℝ×ℝ) := min 1 (((z.1-z.2)/r)^2)
  have hpair : ∀ᵐ z ∂ν.prod ν, |z.1| ≤ r ∧ |z.2| ≤ r :=
    (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually S.seed_support).and
    (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually S.seed_support)
  have bound (z : ℝ×ℝ) (hz : |z.1| ≤ r ∧ |z.2| ≤ r) : |z.1-z.2| ≤ 2*r := by
    have H := (abs_sub z.1 z.2).trans (add_le_add hz.1 hz.2)
    linarith
  have hQ : Integrable Q (ν.prod ν) := by
    refine (integrable_const ((2*r)^2:ℝ)).mono' (by dsimp [Q]; fun_prop) ?_
    filter_upwards [hpair] with z hz
    simpa [Q,Real.norm_eq_abs,abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (bound z hz) 2
  have hC : Integrable C (ν.prod ν) := by
    refine (integrable_const (1:ℝ)).mono' (by dsimp [C]; fun_prop) ?_
    filter_upwards with z
    simp only [C,Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (sq_nonneg ((z.1-z.2)/r)))]
    exact min_le_left _ _
  let D (z : ℝ×ℝ) := quinticKernel (z.1-z.2)-circleWindow L r (z.1:AddCircle L) z.2
  have hD : Integrable D (ν.prod ν) := by
    refine (integrable_const (2:ℝ)).mono' (by dsimp [D,quinticKernel,quintic,Poly.cosineSum,circleWindow,window]; fun_prop) ?_
    filter_upwards with z
    have ht := abs_sub (quinticKernel (z.1-z.2)) (circleWindow L r (z.1:AddCircle L) z.2)
    have hq := quinticKernel_bounds (z.1-z.2)
    have hw : 0 ≤ circleWindow L r (z.1:AddCircle L) z.2 := le_max_left _ _
    have hw' : circleWindow L r (z.1:AddCircle L) z.2 ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
    rw [abs_of_nonneg hq.1,abs_of_nonneg hw] at ht
    change |_-_| ≤ _
    linarith
  have H := integral_mono_ae (hC.sub (hQ.const_mul K)) hD (by
    filter_upwards [hpair] with z hz
    have hn := (AddCircle.norm_coe_eq_abs_iff (p:=L) (x:=z.1-z.2) hL.ne').mpr (by rw [abs_of_pos hL]; exact (bound z hz).trans hs)
    have lower := quintic_curvature (z.1-z.2)
    change 1-K*Q z ≤ quinticKernel (z.1-z.2) at lower
    change C z-K*Q z ≤ D z
    unfold C D circleWindow window
    rw [← AddCircle.coe_sub,hn,sq_abs,div_pow]
    rcases le_total ((z.1-z.2)^2/r^2) 1 with h | h
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]; linarith
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h)]; linarith)
  simp only [Pi.sub_apply] at H
  rw [integral_sub hC (hQ.const_mul K),integral_const_mul,
    show (∫ z, Q z ∂ν.prod ν)=2*S.variance from (centered_pair_moment ν S.first_integrable S.second_integrable S.centered).trans
      (by rw [S.variance_eq])] at H
  have A := scaled_seed_loss S hr
  change _ ≤ ∫ z, C z ∂ν.prod ν at A
  change _ ≤ ∫ z, D z ∂ν.prod ν
  linarith

end DiffBases.Certificate
