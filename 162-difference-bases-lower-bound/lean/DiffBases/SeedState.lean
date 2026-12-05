import DiffBases.CircleWindow
import Mathlib.Probability.ConditionalProbability

open MeasureTheory Set Real ProbabilityTheory
open scoped ENNReal

namespace DiffBases

/-- The probability law within the seed, together with the parameters used
by both replay witnesses. The measure μ is already in centered coordinates. -/
structure SeedState (μ : Measure ℝ) (r p : ℝ) where
  law : Measure ℝ
  mass : ℝ
  variance : ℝ
  relativeVariance : ℝ
  probability : IsProbabilityMeasure law
  mass_eq : mass = μ.real (Icc (-r) r)
  mass_pos : 0 < mass
  mass_le_one : mass ≤ 1
  restrict_eq : ENNReal.ofReal mass • law = μ.restrict (Icc (-r) r)
  dominated : ENNReal.ofReal mass • law ≤ μ
  first_integrable : Integrable (fun x : ℝ ↦ x) law
  second_integrable : Integrable (fun x : ℝ ↦ x^2) law
  centered : (∫ x, x ∂law) = 0
  seed_support : ∀ᵐ x ∂law, |x| ≤ r
  variance_eq : variance = ∫ x, x^2 ∂law
  relative_eq : relativeVariance = variance/r^2
  relative_nonneg : 0 ≤ relativeVariance
  relative_le_one : relativeVariance ≤ 1
  peak_eq : p = mass*(1-relativeVariance)

private theorem centered_projection_window {L r c : ℝ} (μ : Measure ℝ) (d : AddCircle L) :
    (∫ y, circleWindow L r d y ∂μ.map (centeredCoordinate L c)) =
      ∫ x, circleWindow L r (d+(c:AddCircle L)) x ∂μ := by
  rw [integral_map (centeredCoordinate_measurable L c).aemeasurable (by unfold circleWindow window; fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  unfold circleWindow
  rw [centeredCoordinate_coe]
  congr 2
  abel

theorem seed_at_maximum (μ : Measure ℝ) [IsProbabilityMeasure μ] {L r c : ℝ} (hL : 0 < L)
    (hr : 0 < r) (hmax : ∀ b : AddCircle L, (∫ x, circleWindow L r b x ∂μ) ≤
      ∫ x, circleWindow L r (c:AddCircle L) x ∂μ)
    (hp : 0 < ∫ x, circleWindow L r (c:AddCircle L) x ∂μ) :
    Nonempty (SeedState (μ.map (centeredCoordinate L c)) r (∫ x, circleWindow L r (c:AddCircle L) x ∂μ)) := by
  let f := centeredCoordinate L c
  let ν := μ.map f
  let S := Icc (-r) r
  let σ := ProbabilityTheory.cond ν S
  let a := ν.real S
  let v := ∫ x, x^2 ∂σ
  let p := ∫ x, circleWindow L r (c:AddCircle L) x ∂μ
  have hf := centeredCoordinate_measurable L c
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hlift : ∀ᵐ x ∂ν, |x| ≤ L/2 := (ae_map_iff hf.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
    (Filter.Eventually.of_forall (centeredCoordinate_abs hL c))
  have shift := centered_projection_window (L:=L) (r:=r) (c:=c) μ
  have hmax' (b : AddCircle L) : (∫ x, circleWindow L r b x ∂ν) ≤ ∫ x, circleWindow L r 0 x ∂ν := by
    rw [show (∫ x, circleWindow L r b x ∂ν) = _ from shift b,
      show (∫ x, circleWindow L r 0 x ∂ν) = _ from shift 0,zero_add]
    exact hmax _
  have hmean := circle_peak_barycenter ν hL hr hlift measurableSet_Icc Ioo_subset_Icc_self (Subset.rfl (s:=S)) hmax'
  have he : p = ∫ x, window r (-x) ∂ν := by
    change (∫ x, circleWindow L r (c:AddCircle L) x ∂μ) = _
    rw [← zero_add (c:AddCircle L),← centered_projection_window]
    apply integral_congr_ae
    filter_upwards [hlift] with x hx
    have H := (AddCircle.norm_coe_eq_abs_iff (p:=L) (x:=x) hL.ne').mpr (by simpa [abs_of_pos hL] using hx)
    simp [circleWindow,window,H]
  rw [seed_peak_formula ν hr measurableSet_Icc Ioo_subset_Icc_self (Subset.rfl (s:=S))] at he
  have ia : IntegrableOn (fun x : ℝ ↦ x) S ν := continuous_id.integrableOn_Icc
  have ib : IntegrableOn (fun x : ℝ ↦ x^2) S ν := (show Continuous (fun x : ℝ ↦ x^2) by fun_prop).integrableOn_Icc
  have hin : 0 ≤ ∫ x in S, x^2 ∂ν := integral_nonneg (fun _ ↦ sq_nonneg _)
  have ha : 0 < a := by
    change 0 < p at hp
    change p = a-_ at he
    linarith [div_nonneg hin (sq_nonneg r)]
  have has : ν S ≠ 0 := by
    intro hh
    simp [a,measureReal_def,hh] at ha
  have hfin := measure_ne_top ν S
  let : IsProbabilityMeasure σ := cond_isProbabilityMeasure_of_finite has hfin
  have hrest : ENNReal.ofReal a • σ = ν.restrict S := by
    dsimp [a,σ,ProbabilityTheory.cond,measureReal_def]
    rw [ENNReal.ofReal_toReal hfin,smul_smul,ENNReal.mul_inv_cancel has hfin,one_smul]
  have hmean' : (∫ x, x ∂σ) = 0 := by
    change (∫ x in S, x ∂ν) = 0 at hmean
    simp [σ,ProbabilityTheory.cond,integral_smul_measure,hmean]
  have hvar : v = (∫ x in S, x^2 ∂ν)/a := by
    simp [v,σ,ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,a,measureReal_def,div_eq_inv_mul]
  have hsi : ∀ᵐ x ∂σ, |x| ≤ r := by
    apply Measure.ae_smul_measure (μ:=ν.restrict S)
    exact (ae_restrict_mem measurableSet_Icc).mono fun _ h ↦ abs_le.mpr h
  have hvi : Integrable (fun x : ℝ ↦ x^2) σ := ib.smul_measure (ENNReal.inv_ne_top.mpr has)
  have hv : 0 ≤ v := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hvr : v ≤ r^2 := by
    calc v ≤ ∫ _ : ℝ, r^2 ∂σ := integral_mono_ae hvi (integrable_const _) (hsi.mono fun _ h ↦
           by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2)
         _ = _ := by simp
  refine ⟨⟨σ,a,v,v/r^2,inferInstance,rfl,ha,?_,hrest,hrest.le.trans Measure.restrict_le_self,
    ia.smul_measure (ENNReal.inv_ne_top.mpr has),hvi,hmean',hsi,rfl,rfl,div_nonneg hv (sq_nonneg _),
    (div_le_one (sq_pos_of_pos hr)).mpr hvr,?_⟩⟩
  · exact (measureReal_mono (μ:=ν) (subset_univ S)).trans_eq (probReal_univ (μ:=ν))
  · change p = a-_ at he
    rw [hvar]
    field_simp [ha.ne'] at he ⊢
    linarith

end DiffBases
