import MinimumOverlap.Lag
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

def phaseMeasure : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure phaseMeasure := ⟨by
  simp [phaseMeasure, Real.volume_Icc]⟩

private theorem phase_mem : ∀ᵐ u ∂phaseMeasure, u ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

def phaseMean (D : ℝ → ℝ) (d j u : ℝ) : ℝ :=
  ∫ v, D (d*(j+u-v)) ∂phaseMeasure

/-- Average over two independent uniform phases in a unit interval. -/
def smoothLag (D : ℝ → ℝ) (d j : ℝ) : ℝ :=
  ∫ u, phaseMean D d j u ∂phaseMeasure

private theorem phaseIntegrable {D : ℝ → ℝ} (hm : Measurable D) {K : ℝ}
    (hb : ∀ z, ‖D z‖ ≤ K) (d j u : ℝ) :
    Integrable (fun v => D (d*(j+u-v))) phaseMeasure := by
  apply (integrable_const K).mono'
  · exact (hm.comp (measurable_const.mul (measurable_const.sub measurable_id))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => hb _

private theorem meanIntegrable {D : ℝ → ℝ} (hm : Measurable D) {K : ℝ}
    (hb : ∀ z, ‖D z‖ ≤ K) (d j : ℝ) : Integrable (phaseMean D d j) phaseMeasure := by
  have h : Measurable (fun uv : ℝ × ℝ => D (d*(j+uv.1-uv.2))) :=
    hm.comp (measurable_const.mul ((measurable_const.add measurable_fst).sub measurable_snd))
  apply (integrable_const K).mono' (h.stronglyMeasurable.integral_prod_right' (ν := phaseMeasure)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro u
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const K) (Filter.Eventually.of_forall fun _ => hb _)).trans_eq (by simp))

theorem smooth_add {D E : ℝ → ℝ} (hD : Measurable D) (hE : Measurable E) {K L : ℝ}
    (hb : ∀ t, ‖D t‖ ≤ K) (hc : ∀ t, ‖E t‖ ≤ L) (d j : ℝ) :
    smoothLag (fun t => D t + E t) d j = smoothLag D d j + smoothLag E d j := by
  have inner (u : ℝ) : phaseMean (fun t => D t+E t) d j u = phaseMean D d j u + phaseMean E d j u :=
    integral_add (phaseIntegrable hD hb d j u) (phaseIntegrable hE hc d j u)
  unfold smoothLag; simp_rw [inner]; exact integral_add (meanIntegrable hD hb d j) (meanIntegrable hE hc d j)

theorem smooth_triangle {D : ℝ → ℝ} (hm : Measurable D) {K : ℝ}
    (hb : ∀ z, ‖D z‖ ≤ K)
    (hs : ∀ a b, 0 ≤ a → 0 ≤ b → D (a+b) ≤ D a+D b)
    {d j k : ℝ} (hd : 0 ≤ d) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    smoothLag D d (j+k) ≤ smoothLag D d j + smoothLag D d k := by
  have inner (u w : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
      phaseMean D d (j+k) u ≤ D (d*(j+u-w)) + phaseMean D d k w := by
    have H := integral_mono_ae (phaseIntegrable hm hb d (j+k) u)
      ((integrable_const (D (d*(j+u-w)))).add (phaseIntegrable hm hb d k w)) (by
        filter_upwards [phase_mem] with v hv
        change D (d*(j+k+u-v)) ≤ D (d*(j+u-w)) + D (d*(k+w-v))
        rw [show d*(j+k+u-v) = d*(j+u-w)+d*(k+w-v) by ring]
        exact hs _ _ (mul_nonneg hd (by linarith [hu.1,hw.2]))
          (mul_nonneg hd (by linarith [hw.1,hv.2])))
    simp only [Pi.add_apply] at H
    rw [integral_add (integrable_const _) (phaseIntegrable hm hb d k w)] at H
    simpa [phaseMean, smoothLag] using H
  have middle (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      phaseMean D d (j+k) u ≤ phaseMean D d j u + smoothLag D d k := by
    have H := integral_mono_ae (integrable_const (phaseMean D d (j+k) u))
      ((phaseIntegrable hm hb d j u).add (meanIntegrable hm hb d k)) (by
        filter_upwards [phase_mem] with w hw
        exact inner u w hu hw)
    simp only [Pi.add_apply] at H
    rw [integral_add (phaseIntegrable hm hb d j u) (meanIntegrable hm hb d k)] at H
    simpa [smoothLag,phaseMean] using H
  have H := integral_mono_ae (meanIntegrable hm hb d (j+k))
    ((meanIntegrable hm hb d j).add (integrable_const (smoothLag D d k))) (by
      filter_upwards [phase_mem] with u hu
      exact middle u hu)
  simp only [Pi.add_apply] at H
  rw [integral_add (meanIntegrable hm hb d j) (integrable_const _)] at H
  simpa [smoothLag,phaseMean] using H

theorem smooth_dilate {D : ℝ → ℝ} (hm : Measurable D) {K : ℝ}
    (hb : ∀ z, ‖D z‖ ≤ K)
    (hs : ∀ a b, 0 ≤ a → 0 ≤ b → D (a+b) ≤ D a+D b)
    {d j : ℝ} (hd : 0 ≤ d) (hj : 1 ≤ j) (m : ℕ) (hm0 : 0 < m) :
    smoothLag D (m*d) j ≤ m*smoothLag D d j := by
  have Hm (a : ℝ) (ha : 0 ≤ a) : D (m*a) ≤ (m : ℝ)*D a := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
      exact (hs _ _ (mul_nonneg (Nat.cast_nonneg _) ha) ha).trans (add_le_add (ih (by omega)) le_rfl)
  have inner (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      phaseMean D (m*d) j u ≤ m*phaseMean D d j u := by
    unfold phaseMean
    rw [← integral_const_mul]
    apply integral_mono_ae (phaseIntegrable hm hb _ _ _) ((phaseIntegrable hm hb _ _ _).const_mul _)
    filter_upwards [phase_mem] with v hv
    change D ((m*d)*(j+u-v)) ≤ (m:ℝ)*D (d*(j+u-v))
    rw [mul_assoc]
    exact Hm _ (mul_nonneg hd (by linarith [hu.1,hv.2]))
  unfold smoothLag
  rw [← integral_const_mul]
  apply integral_mono_ae (meanIntegrable hm hb _ _) ((meanIntegrable hm hb _ _).const_mul _)
  filter_upwards [phase_mem] with u hu
  exact inner u hu

/-- The symmetrized physical overlap used in the lag inequalities of R2. -/
def evenLag (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (correlation f t + correlation f (-t)) / 2

theorem evenLag_properties {f : ℝ → ℝ} (hm : Measurable f)
    (hs : Function.support f ⊆ Icc 0 2) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hmass : (∫ x, f x) = 1) : Measurable (evenLag f) ∧ (∀ t, ‖evenLag f t‖ ≤ 1) ∧
      (∀ a b, 0 ≤ a → 0 ≤ b → evenLag f (a+b) ≤ evenLag f a + evenLag f b) := by
  have ho : Measurable (otherColor f) :=
    (measurable_const.sub hm).indicator measurableSet_Icc
  have hM : Measurable (correlation f) := by
    have H : Measurable (fun p : ℝ × ℝ => f p.2 * otherColor f (p.2+p.1)) :=
      (hm.comp measurable_snd).mul (ho.comp (measurable_snd.add measurable_fst))
    exact (H.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hD : Measurable (evenLag f) :=
    (hM.add (hM.comp measurable_neg)).div_const 2
  have hfi : Integrable f := by
    by_contra h
    rw [integral_undef h] at hmass
    norm_num at hmass
  have ho01 (x : ℝ) : 0 ≤ otherColor f x ∧ otherColor f x ≤ 1 := by
    by_cases hx : x ∈ Icc (0:ℝ) 2
    · simp only [otherColor, indicator_of_mem hx]
      constructor <;> linarith [(hb x).1, (hb x).2]
    · simp [otherColor,hx]
  have hC (t : ℝ) : 0 ≤ correlation f t ∧ correlation f t ≤ 1 := by
    have hp (x : ℝ) : 0 ≤ f x*otherColor f (x+t) :=
      mul_nonneg (hb x).1 (ho01 _).1
    refine ⟨integral_nonneg hp, ?_⟩
    rw [← hmass]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall hp) hfi
      (Filter.Eventually.of_forall fun x => mul_le_of_le_one_right (hb x).1 (ho01 _).2)
  have hB (t : ℝ) : ‖evenLag f t‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le,evenLag]
    obtain ⟨ha,hb'⟩ := hC t
    obtain ⟨hc,hd'⟩ := hC (-t)
    constructor <;> linarith
  have hS (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b) : evenLag f (a+b) ≤ evenLag f a+evenLag f b := by
    unfold evenLag
    linarith [symmetric_lag_subadditive hm hs hb ha hb']
  exact ⟨hD,hB,hS⟩

theorem profile_lag_inequalities {f : ℝ → ℝ} (hm : Measurable f)
    (hs : Function.support f ⊆ Icc 0 2) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hmass : (∫ x, f x) = 1) {d : ℝ} (hd : 0 ≤ d) :
    (∀ j k : ℕ, 1 ≤ j → 1 ≤ k → smoothLag (evenLag f) d (j+k) ≤
      smoothLag (evenLag f) d j + smoothLag (evenLag f) d k) ∧
    (∀ j m : ℕ, 1 ≤ j → 0 < m → smoothLag (evenLag f) (m*d) j ≤
      m*smoothLag (evenLag f) d j) := by
  obtain ⟨hD,hB,hS⟩ := evenLag_properties hm hs hb hmass
  constructor
  · intro j k hj hk
    exact smooth_triangle hD hB hS hd (by exact_mod_cast hj) (by exact_mod_cast hk)
  · intro j m hj hm'
    exact smooth_dilate hD hB hS hd (by exact_mod_cast hj) m hm'

end
end MinimumOverlap
