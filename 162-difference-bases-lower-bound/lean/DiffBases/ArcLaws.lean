import DiffBases.ArcMoments
import DiffBases.KernelCurvature
import DiffBases.SupportPosition

open MeasureTheory Real Set

namespace DiffBases

/-- All centered-coordinate moments used below are finite, even if the
original line law has no finite moments. -/
theorem coordinate_moments (μ : Measure ℝ) [IsFiniteMeasure μ] {L : ℝ} (hL : 0 < L)
    (c b : ℝ) : Integrable (fun x ↦ centeredCoordinate L c x-b) μ ∧
      Integrable (fun x ↦ (centeredCoordinate L c x-b)^2) μ := by
  let T := centeredCoordinate L c
  have hm : Measurable (fun x ↦ T x-b) := (centeredCoordinate_measurable L c).sub measurable_const
  have H (x : ℝ) : |T x-b| ≤ L/2+|b| := (abs_sub _ _).trans (add_le_add (centeredCoordinate_abs hL c x) le_rfl)
  refine ⟨(integrable_const (L/2+|b|)).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall H),?_⟩
  apply (integrable_const ((L/2+|b|)^2)).mono' (hm.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  simpa [Real.norm_eq_abs,abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (H x) 2

theorem arc_barycenter (μ : Measure ℝ) [IsFiniteMeasure μ] {L c s : ℝ}
    (hL : 0 < L) (_hs : 0 ≤ s) (hpos : 0 < μ.real (centeredArc L c s)) :
    ∃ b : ℝ, |b| ≤ s ∧ (∫ x in centeredArc L c s, centeredCoordinate L c x-b ∂μ) = 0 := by
  let B := centeredArc L c s
  let T := centeredCoordinate L c
  let a := μ.real B
  let b := (∫ x in B, T x ∂μ)/a
  have hB := centeredArc_measurable L c s
  have hint : IntegrableOn T B μ := by simpa [T] using ((coordinate_moments μ hL c 0).1.integrableOn (s:=B))
  have hl := integral_mono_ae (integrable_const (-s)) hint ((ae_restrict_mem hB).mono (fun x hx ↦ (abs_le.mp hx).1))
  have hu := integral_mono_ae hint (integrable_const s) ((ae_restrict_mem hB).mono (fun x hx ↦ (abs_le.mp hx).2))
  rw [setIntegral_const,smul_eq_mul] at hl hu
  have hab : b*a = (∫ x in B, T x ∂μ) := div_mul_cancel₀ _ hpos.ne'
  refine ⟨b,abs_le.mpr ⟨(le_div_iff₀ hpos).mpr (by linarith),(div_le_iff₀ hpos).mpr (by linarith)⟩,?_⟩
  change (∫ x in B, T x-b ∂μ) = _
  rw [integral_sub hint (integrable_const _),setIntegral_const,smul_eq_mul]
  change _ - a*b = 0
  linarith

private theorem harmonic_translate (q : Poly.Coeffs) (n : ℕ) {w L : ℝ} {k : ℤ}
    (hperiod : w*L=k*(2*π)) (c b x : ℝ) : Poly.cosineSum (w*(c+b-x)) n q =
      Poly.cosineSum (w*(centeredCoordinate L c x-b)) n q := by
  induction q generalizing n with
  | nil => rfl
  | cons a as ih =>
    rw [Poly.cosineSum,Poly.cosineSum,ih]
    let m := round (L⁻¹*(x-c))
    have hh : (n:ℝ)*(w*(centeredCoordinate L c x-b)) =
        -(n*(w*(c+b-x)))-((n:ℤ)*m*k:ℤ)*(2*π) := by
      change (n:ℝ)*(w*(x-c-(m:ℝ)*L-b)) = _
      push_cast
      linear_combination -(n:ℝ)*(m:ℝ)*hperiod
    rw [hh,cos_sub_int_mul_two_pi,cos_neg]

theorem cosine_int (q : Poly.Coeffs) (n : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun x ↦ Poly.cosineSum (g x) n q) μ := by
  induction q generalizing n with
  | nil => simp [Poly.cosineSum]
  | cons a as ih =>
    have H : Integrable (fun x ↦ cos (n*g x)) μ := (integrable_const (1:ℝ)).mono'
      (continuous_cos.comp (continuous_const.mul hg)).aestronglyMeasurable (Filter.Eventually.of_forall (fun _ ↦ abs_cos_le_one _))
    exact (H.const_mul _).add (ih _)

private theorem local_harmonic_estimate (μ : Measure ℝ) [IsFiniteMeasure μ] {L w : ℝ} {k : ℤ}
    (hL : 0 < L) (hperiod : w*L=k*(2*π)) (q : Poly.Coeffs) {κ U : ℝ}
    (hpos : (0:ℝ) < q.sum) (h0 : ∀ t, 0 ≤ Poly.cosineSum t 0 q)
    (hκ : ∀ t : ℝ, 1-κ*t^2 ≤ Poly.cosineSum (w*t) 0 q /q.sum)
    (hU : ∀ c : ℝ, (∫ x, Poly.cosineSum (w*(c-x)) 0 q ∂μ) ≤ q.sum*U)
    (c s b : ℝ) :
    μ.real (centeredArc L c s)-κ*(∫ x in centeredArc L c s, (centeredCoordinate L c x-b)^2 ∂μ) ≤ U := by
  let B := centeredArc L c s
  let T := centeredCoordinate L c
  let Q (x : ℝ) := Poly.cosineSum (w*((c+b)-x)) 0 q/q.sum
  have hB := centeredArc_measurable L c s
  have hint := (cosine_int q 0 μ (g:=fun x : ℝ ↦ w*((c+b)-x)) (by fun_prop)).div_const (q.sum:ℝ)
  have ht := (coordinate_moments μ hL c b).2.integrableOn (s:=B)
  have hh : IntegrableOn (fun x ↦ 1-κ*(T x-b)^2) B μ := (integrable_const _).sub (ht.const_mul κ)
  have htest (x : ℝ) : 1-κ*(T x-b)^2 ≤ Q x := by unfold Q; rw [harmonic_translate q 0 hperiod]; exact hκ _
  have hx := (integral_mono hh hint.integrableOn htest).trans (setIntegral_le_integral hint
    (Filter.Eventually.of_forall fun x ↦ div_nonneg (h0 _) hpos.le))
  rw [integral_sub (integrable_const _) (ht.const_mul _),setIntegral_const,smul_eq_mul,mul_one,
    integral_const_mul,integral_div] at hx
  exact hx.trans ((div_le_iff₀ hpos).mpr (by linarith [hU (c+b)]))

open Certificate in
theorem harmonic_arc_estimates (i : Inputs) (μ : Measure ℝ) [IsFiniteMeasure μ] (hi : FourierCaps μ i)
    {L : ℝ} {k : ℤ} (hL : 0 < L) (hperiod : trialFrequency*L=k*(2*π))
    (hk : i.curvature=3509148623108410) (he : i.extraCurve=4136821135643092) (c s b : ℝ) :
    let a := μ.real (centeredArc L c s)
    let M := ∫ x in centeredArc L c s, (centeredCoordinate L c x-b)^2 ∂μ
    a-decode i.curvature*M ≤ decode i.upper ∧ a-decode i.extraCurve*M ≤ decode i.extra := by
  rw [hk,he]
  refine ⟨local_harmonic_estimate μ hL hperiod quintic (by norm_num [quintic]) quintic_nonneg
    quintic_curvature (fun c ↦ (hi c).1) c s b,?_⟩
  exact local_harmonic_estimate μ hL hperiod Poly.r3 (by norm_num [Poly.r3]) Poly.r3_nonneg
    extra_curvature (fun c ↦ (hi c).2) c s b

end DiffBases
