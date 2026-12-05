import DiffBases.ArcMoments
import DiffBases.SlopeSoundness
import DiffBases.KernelCurvature

open Real Set MeasureTheory

namespace DiffBases.Certificate

theorem quinticKernel_bounds (z : ℝ) : 0 ≤ quinticKernel z ∧ quinticKernel z ≤ 1 := by
  refine ⟨div_nonneg (quintic_nonneg _) (by norm_num),?_⟩
  let t := trialFrequency*z
  change Poly.cosineSum t 0 quintic / 125000 ≤ 1
  norm_num [quintic,Poly.cosineSum]
  linarith [cos_le_one t,cos_le_one (2*t),cos_le_one (3*t),cos_le_one (4*t),cos_le_one (5*t)]

theorem quintic_continuous : Continuous quinticKernel := by
  unfold quinticKernel quintic
  simp only [Poly.cosineSum]
  fun_prop

theorem window_product_budget (μ ν σ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hs : σ ≤ μ) (Q W : ℝ × ℝ → ℝ)
    (hQ : Integrable Q (ν.prod μ)) (hW : Integrable W (ν.prod μ))
    (hpos : ∀ p, W p ≤ Q p) {U : ℝ} (hU : ∀ x, (∫ y, Q (x,y) ∂μ) ≤ U) :
    (∫ p, W p ∂ν.prod μ)+(∫ p, Q p-W p ∂ν.prod σ) ≤ U*ν.real univ := by
  have H := integral_mono_measure (Measure.prod_mono (le_refl ν) hs)
    (Filter.Eventually.of_forall fun p ↦ sub_nonneg.mpr (hpos p)) (hQ.sub hW)
  rw [integral_sub hQ hW] at H
  have A := integral_mono hQ.integral_prod_left (integrable_const U) hU
  rw [← integral_prod Q hQ,integral_const,smul_eq_mul] at A
  linarith

/-- The first affine bound for the inner part of the mean window.
The centered lift is tested on its ordinary interval. -/
theorem first_inner_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : Inputs) (s : Slope)
    (valid : SlopeValid i s) (caps : FourierCaps μ i) {L : ℝ} {k : ℤ}
    (hperiod : trialFrequency*L=k*(2*π)) (hL : 0 < L)
    (hr : 0 < decode i.radius) (hk : i.curvature=3509148623108410)
    (ht : decode i.curvature*(decode i.radius)^2 ≤ 1) (hS : 2*decode s.radius ≤ L/2)
    (hU : 0 < decode i.upper) {b : ℝ}
    (hb : ∫ x in Icc (-(decode s.radius)) (decode s.radius), x-b ∂μ = 0)
    (hlocal : μ.real (Icc (-(decode s.radius)) (decode s.radius))-
      decode i.curvature*(∫ x in Icc (-(decode s.radius)) (decode s.radius), (x-b)^2 ∂μ) ≤ decode i.upper) :
    let B := Icc (-(decode s.radius)) (decode s.radius)
    let a := μ.real B
    (∫ z : ℝ×ℝ, circleWindow L (decode i.radius) (z.1:AddCircle L) z.2 ∂(μ.restrict B).prod μ) ≤
      decode i.upper*a-decode s.value*(a-decode i.upper) := by
  let S := decode s.radius
  let B := Icc (-S) S
  let ν := μ.restrict B
  let a := μ.real B
  let K := decode i.curvature
  let U := decode i.upper
  let v := ∫ x in B, (x-b)^2 ∂μ
  let g := decode s.value*K/(2*U)
  let W (p : ℝ×ℝ) := circleWindow L (decode i.radius) (p.1:AddCircle L) p.2
  let Q (p : ℝ×ℝ) := quinticKernel (p.1-p.2)
  have hK : 0 < K := by change 0 < decode i.curvature; rw [hk]; norm_num [decode,unit]
  have hku : U < decode s.value := by
    change (i.upper:ℝ)/(unit:ℝ) < (s.value:ℝ)/(unit:ℝ)
    exact div_lt_div_of_pos_right (by exact_mod_cast valid.1) (by norm_num [unit])
  have hg : 0 ≤ g := div_nonneg (mul_nonneg (hU.trans hku).le hK.le) (by dsimp [U]; linarith)
  have hW : Integrable W (ν.prod μ) := by
    refine (integrable_const (1:ℝ)).mono' (by dsimp [W,circleWindow,window]; fun_prop) ?_
    filter_upwards with p
    dsimp [W,circleWindow,window]
    rw [abs_of_nonneg (le_max_left (0:ℝ) _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  have hQ : Integrable Q (ν.prod μ) := by
    refine (integrable_const (1:ℝ)).mono' (quintic_continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable ?_
    filter_upwards with p
    simpa [Q,Real.norm_eq_abs,abs_of_nonneg (quinticKernel_bounds _).1] using (quinticKernel_bounds (p.1-p.2)).2
  have hpos (p : ℝ×ℝ) : W p ≤ Q p := by
    simpa only [Q,W,quinticKernel,show (quintic.sum:ℝ)=125000 by norm_num [quintic]]
      using quintic_circle_majorant hperiod hr (hk ▸ ht) p.1 p.2
  have hupper (x : ℝ) : (∫ y, Q (x,y) ∂μ) ≤ U := by
    change (∫ y, Poly.cosineSum (trialFrequency*(x-y)) 0 quintic/125000 ∂μ) ≤ _
    rw [integral_div]
    exact (div_le_iff₀ (by norm_num)).mpr (by simpa [U,quintic,mul_comm] using (caps x).1)
  have H := window_product_budget μ ν ν Measure.restrict_le_self Q W hQ hW hpos hupper
  have hm : ν.real univ=a := by simp [ν,a,measureReal_def]
  rw [hm] at H
  have W0 := integral_nonneg_of_ae (μ:=ν.prod ν) (Filter.Eventually.of_forall fun p ↦ sub_nonneg.mpr (hpos p))
  change (∫ p, W p ∂ν.prod μ) ≤ U*a-decode s.value*(a-U)
  by_cases ha : a ≤ U
  · linarith [mul_nonpos_of_nonneg_of_nonpos (hU.trans hku).le (sub_nonpos.mpr ha)]
  have h1 : IntegrableOn (fun x : ℝ ↦ x-b) B μ := (continuous_id.sub continuous_const).integrableOn_Icc
  have h2 : IntegrableOn (fun x : ℝ ↦ (x-b)^2) B μ := ((continuous_id.sub continuous_const).pow 2).integrableOn_Icc
  have hmoment := finite_pair_moment ν h1 h2 hb
  rw [hm] at hmoment
  let D (p : ℝ×ℝ) := ((p.2-b)-(p.1-b))^2
  have hD : Integrable D (ν.prod ν) := by
    refine (integrable_const ((2*S)^2:ℝ)).mono' (by dsimp [D]; fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_restrict_mem (μ:=μ) (s:=B) measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_restrict_mem (μ:=μ) (s:=B) measurableSet_Icc)] with p hx hy
    have hh := (abs_sub p.2 p.1).trans (add_le_add (abs_le.mpr hy) (abs_le.mpr hx))
    have hsmall : |p.2-p.1| ≤ 2*S := by linarith
    have hd : D p=(p.2-p.1)^2 := by dsimp [D]; ring
    simpa only [hd,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (p.2-p.1)),sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsmall 2
  have inner := integral_mono_ae (hD.const_mul g) ((hQ.sub hW).mono_measure
    (Measure.prod_mono (le_refl ν) Measure.restrict_le_self)) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_restrict_mem (μ:=μ) (s:=B) measurableSet_Icc),
        Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_restrict_mem (μ:=μ) (s:=B) measurableSet_Icc)] with p hx hy
      have hh := (abs_sub p.1 p.2).trans (add_le_add (abs_le.mpr hx) (abs_le.mpr hy))
      have hsmall : |p.1-p.2| ≤ 2*S := by linarith
      have hnorm := (AddCircle.norm_coe_eq_abs_iff (p:=L) (x:=p.1-p.2) hL.ne').mpr (by rw [abs_of_pos hL]; exact hsmall.trans hS)
      have hd : D p=(p.1-p.2)^2 := by dsimp [D]; ring
      change g*D p ≤ Q p-W p
      rw [hd]
      simpa only [Q,W,g,K,U,circleWindow,← AddCircle.coe_sub,hnorm,window,sq_abs] using valid.2 (p.1-p.2) hsmall)
  simp only [Pi.sub_apply] at inner
  rw [integral_const_mul,show (∫ p, D p ∂ν.prod ν)=2*a*v from hmoment] at inner
  have hv : 0 ≤ v := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hcost : a-K*v ≤ U := hlocal
  have hg' : g*(2*U)=decode s.value*K := by unfold g; field_simp [show U ≠ 0 from hU.ne']
  have hh : decode s.value*(a-U) ≤ g*(2*a*v) := by
    calc decode s.value*(a-U) ≤ decode s.value*(K*v) := mul_le_mul_of_nonneg_left (by linarith) (hU.trans hku).le
         _ = g*(2*U*v) := by rw [← mul_assoc,← hg']; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge ha) hv]) hg
  linarith

end DiffBases.Certificate
