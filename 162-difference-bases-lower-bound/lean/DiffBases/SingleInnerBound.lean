import DiffBases.SingleDomainFacts
import DiffBases.ProjectedLaws
import DiffBases.SecondInner

open MeasureTheory Set Real

namespace DiffBases.Certificate

private theorem fixed_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring

private theorem interval_barycenter (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) :
    ∃ b : ℝ, (∫ x in Icc (-s) s, x-b ∂μ)=0 := by
  let B := Icc (-s) s
  let a := μ.real B
  by_cases h : a=0
  · have H : μ B=0 := by
      by_contra hn
      have hh := ENNReal.toReal_pos hn (measure_ne_top μ B)
      exact h.not_gt hh
    refine ⟨0,?_⟩
    exact setIntegral_measure_zero _ H
  · let b := (∫ x in B, x ∂μ)/a
    refine ⟨b,?_⟩
    have I : IntegrableOn (fun x : ℝ ↦ x) B μ := continuous_id.integrableOn_Icc
    rw [integral_sub I (integrable_const b),setIntegral_const,smul_eq_mul]
    change _ - a*b=0
    have hh : b*a=(∫ x in B, x ∂μ) := div_mul_cancel₀ _ h
    linarith

private theorem ordinary_local_bound (μ : Measure ℝ) [IsFiniteMeasure μ] {i : Inputs}
    (F : FourierCaps μ i) (hk : i.curvature=3509148623108410) (s b : ℝ) :
    μ.real (Icc (-s) s)-decode i.curvature*(∫ x in Icc (-s) s, (x-b)^2 ∂μ) ≤ decode i.upper := by
  let B := Icc (-s) s
  let Q (x : ℝ) := quinticKernel (b-x)
  let K := decode i.curvature
  have intQ : Integrable Q μ := (integrable_const (1:ℝ)).mono'
    (quintic_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Q,Real.norm_eq_abs,abs_of_nonneg (quinticKernel_bounds (b-x)).1] using (quinticKernel_bounds (b-x)).2)
  have intY : IntegrableOn (fun x : ℝ ↦ (x-b)^2) B μ := ((continuous_id.sub continuous_const).pow 2).integrableOn_Icc
  have U : (∫ x, Q x ∂μ) ≤ decode i.upper := by
    change (∫ x, Poly.cosineSum (trialFrequency*(b-x)) 0 quintic/125000 ∂μ) ≤ _
    rw [integral_div]; apply (div_le_iff₀ (by norm_num)).mpr
    simpa [quintic,mul_comm] using (F b).1
  have H := integral_mono ((integrable_const (1:ℝ)).sub (intY.const_mul K)) intQ.integrableOn (fun x ↦
    show 1-K*(x-b)^2 ≤ Q x from by
      have H := quintic_curvature (b-x)
      rw [← hk] at H
      change 1-K*(b-x)^2 ≤ Q x at H
      convert H using 1; ring)
  simp only [Pi.sub_apply] at H
  rw [integral_sub (integrable_const _) (intY.const_mul K),setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at H
  exact H.trans ((setIntegral_le_integral intQ (Filter.Eventually.of_forall fun _ ↦ (quinticKernel_bounds _).1)).trans U)

theorem single_inner_estimates {μ : Measure ℝ} [IsProbabilityMeasure μ] {i : Inputs} {L : ℝ} {k : ℤ}
    (C : Candidate i μ L) (hp : trialFrequency*L=k*(2*π)) (hL : 1398/1000 ≤ L)
    (hk : i.curvature=3509148623108410) (hr : 0 < decode i.radius) (hR : decode i.radius ≤ 39/1000)
    (b : Box) (a v : ℤ) (sl : Slope) (valid : SlopeValid i sl) (hU : 0 < decode i.upper)
    (dom : SingleDomainFacts i b sl (singleValues i b a v sl)) (ha : 0 ≤ a)
    (hA : decode a ≤ C.seed.mass) (hxl : 0 ≤ b.xl)
    (hx : C.seed.relativeVariance ∈ Icc (decode b.xl) (decode b.xh))
    (hph : (∫ x, circleWindow L (decode i.radius) (C.center:AddCircle L) x ∂μ) ≤ decode b.ph)
    (hpu : decode b.ph ≤ decode i.upper) :
    let q := singleValues i b a v sl
    let ν := μ.map (centeredCoordinate L C.center)
    let B := circleBall L 0 (decode sl.radius)
    let inner := ∫ x in B, potential ν L (decode i.radius) x ∂ν
    inner ≤ decode i.upper*ν.real B-decode sl.value*(ν.real B-decode i.upper) ∧
      inner ≤ decode b.ph*ν.real B-decode q.credit := by
  let ν := μ.map (centeredCoordinate L C.center)
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L C.center).aemeasurable).mpr inferInstance
  let s := decode sl.radius
  let r := decode i.radius
  let S := C.seed
  let B := circleBall L 0 s
  let I := Icc (-s) s
  have posL : 0 < L := by linarith
  have F := centered_fourier_caps hp C.fourier C.center
  have hs : 2*s ≤ L/2 := by
    have H := dom.shell_lt
    norm_num [unit] at H
    have hh : (2:ℝ)*sl.radius < 39800000000000 := by exact_mod_cast H
    dsimp [s,decode,unit]; linarith
  have hK : decode i.curvature*r^2 ≤ 1 := by rw [hk]; norm_num [decode,unit]; nlinarith [mul_self_le_mul_self hr.le hR]
  have hP (x : ℝ) : potential ν L r x ≤ decode b.ph := (centered_actual_peak μ C.maximum (x:AddCircle L)).trans hph
  have eB : ν.restrict B=ν.restrict I := centered_ball_interval posL C.center s
  have eMass : ν.real B=ν.real I := by
    have H := congrArg (fun M : Measure ℝ ↦ M.real univ) eB
    simpa only [measureReal_def,Measure.restrict_apply_univ] using H
  have hrs : r ≤ s := div_le_div_of_nonneg_right (by exact_mod_cast dom.rs) (by norm_num [unit])
  obtain ⟨bary,hbary⟩ := interval_barycenter ν s
  have A := first_inner_bound ν i sl valid F hp posL hr hk hK hs hU hbary (ordinary_local_bound ν F hk s bary)
  let W (z : ℝ×ℝ) := circleWindow L r (z.1:AddCircle L) z.2
  have iW : Integrable W ((ν.restrict I).prod ν) := (integrable_const (1:ℝ)).mono'
    (by dsimp [W,circleWindow,window]; fun_prop) (Filter.Eventually.of_forall fun _ ↦ circleWindow_abs_le _ _ _ _)
  change (∫ z, W z ∂(ν.restrict I).prod ν) ≤ _ at A
  rw [integral_prod W iW] at A
  have normal (c : ℝ) : (∫ x, quinticKernel (c-x) ∂ν) ≤ decode i.upper := by
    unfold quinticKernel; rw [integral_div]
    exact (div_le_iff₀ (by norm_num)).mpr (by simpa [quintic,mul_comm] using (F c).1)
  have H := second_inner_bound ν S hr posL (by linarith) hrs hpu C.seed_arc hP normal (fun x y ↦ by
    simpa only [quinticKernel,show (quintic.sum:ℝ)=125000 by norm_num [quintic]] using quintic_circle_majorant hp hr (hk ▸ hK) x y)
  have HV : r^2*S.relativeVariance=S.variance := by rw [S.relative_eq]; dsimp only [r]; field_simp [hr.ne']
  have coeff : 0 ≤ 1/2-2*decode i.curvature*r^2 := by
    rw [hk]; norm_num [decode,unit]; nlinarith [mul_self_le_mul_self hr.le hR]
  have credit := inner_credit_sound ha hA hxl hx (by omega : 0 ≤ i.curvature) coeff HV
  rw [hk] at credit
  change _ ∧ _ 
  constructor
  · change (∫ x, potential ν L r x ∂ν.restrict B) ≤ decode i.upper*ν.real B-decode sl.value*(ν.real B-decode i.upper)
    rw [eB,eMass]
    exact A
  · change (∫ x, potential ν L r x ∂ν.restrict B) ≤ decode b.ph*ν.real B-decode (innerCredit i b a)
    rw [eB,eMass]
    change (∫ x, potential ν L r x ∂ν.restrict I) ≤ decode b.ph*ν.real I-_ at H
    linarith

end DiffBases.Certificate
