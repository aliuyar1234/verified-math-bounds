import DiffBases.SeedGap

open Real Set MeasureTheory

namespace DiffBases.Certificate

/-- Subtract the gap spent on two seed samples, then use the peak bound
on the rest of the inner interval. -/
theorem second_inner_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {r p L s ℓ U A : ℝ}
    (S : SeedState μ r p) (hr : 0 < r) (hL : 0 < L) (hs : 2*r ≤ L/2) (hrs : r ≤ s)
    (hℓ : ℓ ≤ U) (hA : S.mass ≤ A)
    (hpeak : ∀ x : ℝ, (∫ y, circleWindow L r (x:AddCircle L) y ∂μ) ≤ ℓ)
    (hQ : ∀ x : ℝ, (∫ y, quinticKernel (x-y) ∂μ) ≤ U)
    (hmajor : ∀ x y : ℝ, circleWindow L r (x:AddCircle L) y ≤ quinticKernel (x-y)) :
    let x := S.relativeVariance
    let V := max 0 (S.mass^2*(max 0 (max (x/2) (2*x-4*x*sqrt x-x^2)-2*decode 3509148623108410*S.variance))-(U-ℓ)*A)
    (∫ z in Icc (-s) s, ∫ y, circleWindow L r (z:AddCircle L) y ∂μ ∂μ) ≤ ℓ*μ.real (Icc (-s) s)-V := by
  let I := Icc (-r) r
  let B := Icc (-s) s
  let ν := μ.restrict I
  let W (p : ℝ×ℝ) := circleWindow L r (p.1:AddCircle L) p.2
  let Q (p : ℝ×ℝ) := quinticKernel (p.1-p.2)
  let a := S.mass
  let x := S.relativeVariance
  let K := decode 3509148623108410
  let spread := max (x/2) (2*x-4*x*sqrt x-x^2)-2*K*S.variance
  have intW (σ : Measure ℝ) [IsFiniteMeasure σ] : Integrable W (σ.prod μ) := by
    refine (integrable_const (1:ℝ)).mono' (by dsimp [W,circleWindow,window]; fun_prop) ?_
    filter_upwards with z
    dsimp [W,circleWindow,window]
    rw [abs_of_nonneg (le_max_left (0:ℝ) _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  have intQ : Integrable Q (ν.prod μ) := by
    refine (integrable_const (1:ℝ)).mono' (quintic_continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable ?_
    filter_upwards with z
    simpa [Q,Real.norm_eq_abs,abs_of_nonneg (quinticKernel_bounds _).1] using (quinticKernel_bounds (z.1-z.2)).2
  have charged := window_product_budget μ ν ν Measure.restrict_le_self Q W intQ (intW ν) (fun z ↦ hmajor z.1 z.2) hQ
  let P (z : ℝ) := ∫ y, W (z,y) ∂μ
  have hmass : ν.real univ=a := by simp [ν,I,a,measureReal_def,S.mass_eq]
  rw [hmass,integral_prod W (intW ν)] at charged
  let : IsProbabilityMeasure S.law := S.probability
  have heq : ν=ENNReal.ofReal a • S.law := S.restrict_eq.symm
  have hseed : (∫ z, Q z-W z ∂ν.prod ν) =
      a^2*(∫ z, Q z-W z ∂S.law.prod S.law) := by
    rw [heq,Measure.prod_smul_left,Measure.prod_smul_right,integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal S.mass_pos.le,smul_eq_mul,smul_eq_mul]
    ring
  have hgap := seed_quintic_gap S hr hL hs
  have hn : 0 ≤ ∫ z, Q z-W z ∂S.law.prod S.law := integral_nonneg (fun z ↦ sub_nonneg.mpr (hmajor z.1 z.2))
  have hpay := mul_le_mul_of_nonneg_left (max_le hn hgap) (sq_nonneg a)
  change a^2*max 0 spread ≤ _ at hpay
  rw [← hseed] at hpay
  have inc : I ⊆ B := Icc_subset_Icc (neg_le_neg hrs) hrs
  have ip : Integrable P μ := (intW μ).integral_prod_left
  have H := integral_mono (ip.integrableOn (s:=B)) (integrable_const ℓ) hpeak
  have G := integral_mono (ip.integrableOn (s:=B \ I)) (integrable_const ℓ) hpeak
  rw [setIntegral_const,smul_eq_mul] at H G
  rw [setIntegral_sdiff measurableSet_Icc ip.integrableOn inc,measureReal_sdiff inc measurableSet_Icc] at G
  change _ ≤ ℓ*μ.real B-max 0 (a^2*max 0 spread-(U-ℓ)*A)
  change (∫ z in I, P z ∂μ)+(∫ z, Q z-W z ∂ν.prod ν) ≤ U*a at charged
  have ha : μ.real I=a := S.mass_eq.symm
  rw [ha] at G
  change (∫ z in B, P z ∂μ) ≤ _
  apply le_sub_iff_add_le.mpr
  rw [add_max]
  apply max_le
  · linarith
  · change (∫ z in B, P z ∂μ)-(∫ z in I, P z ∂μ) ≤ _ at G
    linarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hℓ)]

end DiffBases.Certificate
