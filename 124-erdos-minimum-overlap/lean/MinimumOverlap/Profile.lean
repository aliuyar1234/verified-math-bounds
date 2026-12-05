import MinimumOverlap.Moment
import MinimumOverlap.Dual.Price

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

private theorem unit (F : ℝ → ℝ) : (∫ x, F x ∂phaseMeasure) = ∫ x in (0:ℝ)..1, F x := by
  rw [phaseMeasure,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]

theorem other_involution {f : ℝ → ℝ} (hs : Function.support f ⊆ Icc 0 2) : otherColor (otherColor f) = f := by
  ext x; by_cases h : x ∈ Icc (0:ℝ) 2
  · simp [otherColor,h]
  · have H : f x = 0 := by by_contra hn; exact h (hs hn)
    simp [otherColor,h,H]

theorem other_peak {f : ℝ → ℝ} (hs : Function.support f ⊆ Icc 0 2) (t : ℝ) :
    correlation (otherColor f) t = correlation f (-t) := by
  unfold correlation; rw [other_involution hs,← integral_add_right_eq_self (fun x => f x * otherColor f (x + -t)) t]
  simp [mul_comm]

theorem other_firstMoment {f : ℝ → ℝ} (hs : Function.support f ⊆ Icc 0 2) : firstMoment (otherColor f) = -firstMoment f := by
  unfold firstMoment spin; rw [other_involution hs]
  simp only [← neg_sub (f _) (otherColor f _), mul_neg,integral_neg,neg_neg]

theorem moment_range {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1) : |firstMoment f| ≤ 1 := by
  obtain ⟨_,hS,hB,_⟩ := spin_properties hf hs hb hm
  let W (x : ℝ) := (Icc (0:ℝ) 2).indicator (fun z => |z-1|) x
  have hw : Integrable W :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have iw : (∫ x, W x) = 1 := by
    rw [show (∫ x, W x) = ∫ x in (0:ℝ)..2, |x-1| by unfold W; rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by norm_num)]]
    have I (a b : ℝ) : IntervalIntegrable (fun x : ℝ => |x-1|) volume a b := (continuous_abs.comp (continuous_id.sub (continuous_const (y := (1:ℝ))))).intervalIntegrable (μ := volume) a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (I 0 1) (I 1 2)]
    have h1 : (∫ x in (0:ℝ)..1, |x-1|) = ∫ x in (0:ℝ)..1, 1-x := by
      apply intervalIntegral.integral_congr; intro x hx; rw [uIcc_of_le zero_le_one] at hx
      dsimp only; rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; ring
    have h2 : (∫ x in (1:ℝ)..2, |x-1|) = ∫ x in (1:ℝ)..2, x-1 := by
      apply intervalIntegral.integral_congr; intro x hx; rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
      exact abs_of_nonneg (sub_nonneg.mpr hx.1)
    have hI (l r : ℝ) : IntervalIntegrable (fun x : ℝ => x) volume l r := continuous_id.intervalIntegrable ..
    rw [h1,h2,intervalIntegral.integral_sub (intervalIntegrable_const (c := (1:ℝ))) (hI 0 1),
      intervalIntegral.integral_sub (hI 1 2) (intervalIntegrable_const (c := (1:ℝ))),integral_id,integral_id]; norm_num
  rw [firstMoment,abs_neg,← Real.norm_eq_abs]
  apply le_trans _ iw.le
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hw
  filter_upwards with x
  by_cases hx : x ∈ Icc (0:ℝ) 2
  · simp only [Real.norm_eq_abs,abs_mul,W,indicator_of_mem hx]
    exact mul_le_of_le_one_right (abs_nonneg _) (hB x)
  · have H : spin f x = 0 := by by_contra hn; exact hx (hS hn)
    simp [H,W,hx]

private theorem outside_corr {f : ℝ → ℝ} (hs : Function.support f ⊆ Icc 0 2) {t : ℝ}
    (h : 2 < t ∨ t < -2) : correlation f t = 0 := by
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases h0 : f x = 0
  · simp [h0]
  · have h' := hs h0
    have hn : x+t ∉ Icc (0:ℝ) 2 := by intro hx; rcases h with h | h <;> linarith [hx.1,hx.2,h'.1,h'.2]
    simp [otherColor,hn]

private theorem half_tent (C : ℝ → ℝ) {M : ℝ} (hB : ∀ z, 0 ≤ C z ∧ C z ≤ M)
    {d n : ℝ} (hd : 0 < d) (hs : d*n = 2) (hz : ∀ z, 2 < z → C z = 0) :
    smoothLag C d n ≤ M/2 := by
  have M0 := (hB 0).1.trans (hB 0).2
  have H (u : ℝ) (hu : u ∈ Icc 0 1) : phaseMean C d n u ≤ M*(1-u) := by
    let b := (Ici u).indicator (fun _ : ℝ => M)
    have bi : Integrable b phaseMeasure := (integrable_const M).indicator measurableSet_Ici
    have hb : (∫ v, b v ∂phaseMeasure) = M*(1-u) := by
      rw [show (∫ v, b v ∂phaseMeasure) = ∫ _v in Ici u ∩ Icc (0:ℝ) 1, M by
        unfold b; rw [phaseMeasure,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]]
      have eq : Ici u ∩ Icc (0:ℝ) 1 = Icc u 1 := by ext x; simp; grind [hu.1]
      rw [eq,setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hu.2,mul_comm]
    rw [← hb]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => (hB _).1) bi
    filter_upwards with v; by_cases hv : u ≤ v
    · simpa [b,hv] using (hB (d*(n+u-v))).2
    · have h' : 2 < d*(n+u-v) := by nlinarith [mul_pos hd (sub_pos.mpr (lt_of_not_ge hv))]
      simp [hz _ h',b,hv]
  have cap : Integrable (fun u : ℝ => M*(1-u)) phaseMeasure := by
    exact ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc)
  have H' := integral_mono_of_nonneg (μ := phaseMeasure) (f := phaseMean C d n)
    (Filter.Eventually.of_forall fun u => integral_nonneg (fun _ => (hB _).1)) cap
    ((ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).mono H)
  unfold smoothLag
  apply H'.trans_eq
  have hI : IntervalIntegrable (fun u : ℝ => u) volume 0 1 := continuous_id.intervalIntegrable ..
  rw [unit,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (intervalIntegrable_const (c := (1:ℝ))) hI,integral_id]
  norm_num; ring

theorem measurable_correlation {f : ℝ → ℝ} (hf : Measurable f) : Measurable (correlation f) := by
  have hg : Measurable (otherColor f) := (measurable_const.sub hf).indicator measurableSet_Icc
  have h : Measurable (fun p : ℝ × ℝ => f p.2 * otherColor f (p.2+p.1)) :=
    (hf.comp measurable_snd).mul (hg.comp (measurable_snd.add measurable_fst))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private theorem smooth_reflected (C : ℝ → ℝ) (hm : Measurable C) {K : ℝ} (hb : ∀ t, ‖C t‖ ≤ K)
    (d j : ℝ) : smoothLag (fun x => C (-x)) d j = smoothLag C d (-j) := by
  let F (u v : ℝ) := C (d*(-j+u-v))
  have integr : Integrable (Function.uncurry F) (phaseMeasure.prod phaseMeasure) := by
    apply (integrable_const K).mono' (hm.comp (measurable_const.mul ((measurable_const.add measurable_fst).sub measurable_snd))).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun _ => hb _
  change _ = ∫ u, ∫ v, F u v ∂phaseMeasure ∂phaseMeasure
  rw [integral_integral_swap integr]; apply integral_congr_ae; filter_upwards with u
  apply integral_congr_ae; filter_upwards with v; change C _ = C _; congr 1; ring

theorem smoothed_caps {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {M : ℝ} (hM : ∀ t, correlation f t ≤ M)
    {n : ℕ} {d : ℝ} (hd : 0 < d) (hsize : (n:ℝ)*d=2) :
    (∀ j, 0 ≤ smoothLag (correlation f) d j ∧ smoothLag (correlation f) d j ≤ M) ∧
    smoothLag (correlation f) d n ≤ M/2 ∧ smoothLag (correlation f) d (-n) ≤ M/2 := by
  have h01 (t : ℝ) : 0 ≤ correlation f t ∧ correlation f t ≤ M := ⟨integral_nonneg (fun x => mul_nonneg (hb x).1 (other_range hb _).1),hM t⟩
  have hnorm (t : ℝ) : ‖correlation f t‖ ≤ M := (abs_of_nonneg (h01 t).1).le.trans (hM t)
  have size' : d*(n:ℝ) = 2 := by linarith only [hsize]
  refine ⟨?_,half_tent _ h01 hd size' (fun t ht => outside_corr hs (Or.inl ht)),?_⟩
  · intro j
    have avg (F : ℝ → ℝ) (h : ∀ x, 0 ≤ F x ∧ F x ≤ M) :
        0 ≤ (∫ x, F x ∂phaseMeasure) ∧ (∫ x, F x ∂phaseMeasure) ≤ M :=
      ⟨integral_nonneg (fun x => (h x).1),(integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (h x).1)
        (integrable_const M) (Filter.Eventually.of_forall fun x => (h x).2)).trans_eq (by simp)⟩
    exact avg _ (fun u => avg _ (fun v => h01 _))
  · rw [← smooth_reflected _ (measurable_correlation hf) hnorm]
    exact half_tent _ (fun z => h01 (-z)) hd size' (fun z hz => outside_corr hs (Or.inr (by linarith)))

theorem smooth_even_profile {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {M : ℝ} (hM : ∀ t, correlation f t ≤ M) (d j : ℝ) :
    smoothLag (evenLag f) d j = (smoothLag (correlation f) d j + smoothLag (correlation f) d (-j))/2 := by
  have hnorm (t : ℝ) : ‖correlation f t‖ ≤ M := by
    have h : 0 ≤ correlation f t := integral_nonneg (fun x => mul_nonneg (hb x).1 (other_range hb (x+t)).1)
    rw [Real.norm_eq_abs,abs_of_nonneg h]; exact hM t
  have hm := measurable_correlation hf
  have H := smooth_add hm (hm.comp measurable_neg) hnorm (fun t => hnorm (-t)) d j
  change smoothLag (fun t => correlation f t + correlation f (-t)) d j = smoothLag (correlation f) d j + smoothLag (fun t => correlation f (-t)) d j at H
  rw [← smooth_reflected _ hm hnorm,H.symm]
  simp [evenLag,smoothLag,phaseMean,integral_div]

end
end MinimumOverlap
