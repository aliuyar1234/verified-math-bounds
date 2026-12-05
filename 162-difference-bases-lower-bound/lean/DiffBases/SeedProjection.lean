import DiffBases.ArcLaws
import DiffBases.SeedState

open MeasureTheory Set Real

namespace DiffBases

/-- Return the seed mass, its centered first moment and its second moment
to the original physical line. -/
theorem seed_projection {μ : Measure ℝ} {L c r p : ℝ}
    (S : SeedState (μ.map (centeredCoordinate L c)) r p) :
    let T := centeredCoordinate L c
    let B := centeredArc L c r
    μ.real B = S.mass ∧ (∫ x in B, T x ∂μ)=0 ∧ (∫ x in B, (T x)^2 ∂μ) = S.mass*S.variance := by
  let T := centeredCoordinate L c
  let B := centeredArc L c r
  let I := Icc (-r) r
  let ν := μ.map T
  have hm := centeredCoordinate_measurable L c
  have hB : B = T ⁻¹' I := by ext x; change |T x| ≤ r ↔ -r ≤ T x ∧ T x ≤ r; exact abs_le
  have hz : (∫ x in I, x ∂ν)=0 := by
    rw [← S.restrict_eq,integral_smul_measure,S.centered,smul_zero]
  have hv : (∫ x in I, x^2 ∂ν)=S.mass*S.variance := by
    rw [← S.restrict_eq,integral_smul_measure,← S.variance_eq,ENNReal.toReal_ofReal S.mass_pos.le,smul_eq_mul]
  have hreal : μ.real B = S.mass := by
    rw [S.mass_eq]
    change (μ B).toReal = (μ.map T I).toReal
    rw [Measure.map_apply hm measurableSet_Icc,hB]
  refine ⟨hreal,?_,?_⟩
  · change (∫ x in B, T x ∂μ) = 0
    rw [hB,← setIntegral_map (f:=fun x : ℝ ↦ x) measurableSet_Icc (by fun_prop) hm.aemeasurable]; exact hz
  · change (∫ x in B, (T x)^2 ∂μ) = _
    rw [hB,← setIntegral_map (f:=fun x : ℝ ↦ x^2) measurableSet_Icc (by fun_prop) hm.aemeasurable]; exact hv

open Certificate in
theorem physical_peak_upper (μ : Measure ℝ) [IsFiniteMeasure μ] {i : Inputs}
    (caps : FourierCaps μ i) {L r : ℝ} {k : ℤ} (period : trialFrequency*L=k*(2*π))
    (hr : 0 < r) (hk : decode 3509148623108410*r^2 ≤ 1) (c : ℝ) :
    (∫ x, circleWindow L r (c:AddCircle L) x ∂μ) ≤ decode i.upper := by
  have hI : Integrable (circleWindow L r (c:AddCircle L)) μ := by
    refine (integrable_const (1:ℝ)).mono' (by unfold circleWindow window; fun_prop) ?_
    filter_upwards with x
    unfold circleWindow window
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  have hQ := (cosine_int quintic 0 μ (g:=fun x : ℝ ↦ trialFrequency*(c-x)) (by fun_prop)).div_const (quintic.sum:ℝ)
  have H := integral_mono hI hQ (quintic_circle_majorant period hr hk c)
  rw [integral_div] at H
  exact H.trans ((div_le_iff₀ (by norm_num [quintic])).mpr (by linarith [(caps c).1]))

end DiffBases
