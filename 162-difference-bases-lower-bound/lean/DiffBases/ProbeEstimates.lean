import DiffBases.ProjectedLaws
import DiffBases.ProbeRounding

open MeasureTheory Set Real

namespace DiffBases.Certificate

def splitFactors : List ℤ := [1,2,3,4,5,6,8,10,12,15,20]

def probeTail (r t v : ℤ) := splitFactors.foldl (fun acc j ↦
  let g := r*j/20
  let height := max 0 (unit-div (mul (r-g) (r-g)) (mulUp t t))
  min acc (height+divUp v (mul g g))) unit

def probeMaximum (i : Inputs) (b : Box) (t : ℤ) := if t ≤ i.radius then b.ph else
  let lam := div (mul i.radius i.radius) (mulUp t t)
  let cap := arc i t
  min i.upper (mulUp lam (min b.ph cap)+mulUp (unit-lam) cap)

private theorem monotone_d : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
private theorem square_upper (a : ℤ) : (decode a)^2 ≤ decode (mulUp a a) := by simpa [sq] using mulUp_sound a a
private theorem dunit : decode unit=1 := by norm_num [decode,unit]

theorem Candidate.probe_tail {i : Inputs} {μ : Measure ℝ} {L : ℝ} (C : Candidate i μ L)
    (hL : 0 < L) {t v : ℤ} (ht : 0 < t) (hv : C.seed.variance ≤ decode v)
    (dom : ∀ j ∈ splitFactors, let g := i.radius*j/20; 0 < g ∧ g ≤ i.radius ∧ 0 < mul g g)
    {y : ℝ} (hy : y ∉ circleBall L 0 (decode i.radius)) :
    let ν := μ.map (centeredCoordinate L C.center)
    (∫ x in circleBall L 0 (decode i.radius), circleWindow L (decode t) (y:AddCircle L) x ∂ν) ≤
      C.seed.mass*decode (probeTail i.radius t v) := by
  let S := C.seed
  let : IsProbabilityMeasure S.law := S.probability
  let P := ∫ z, circleWindow L (decode t) (y:AddCircle L) z ∂S.law
  have H (j : ℤ) (hj : j ∈ splitFactors) :
      let g := i.radius*j/20
      P ≤ decode (max 0 (unit-div (mul (i.radius-g) (i.radius-g)) (mulUp t t))+divUp v (mul g g)) := by
    obtain ⟨hg,hgr,hg2⟩ := dom j hj
    have H := probe_seed_tail ((decoded_pos_iff _).mpr ht) ((decoded_pos_iff _).mpr hg) (monotone_d hgr)
      S.law S.second_integrable (y:AddCircle L) (le_of_not_ge (fun h ↦ hy (circleBall_zero_iff.mpr h)))
    rw [← S.variance_eq] at H
    exact H.trans (tail_step_sound _ _ _ _ ht hg2 (S.variance_eq.symm ▸ integral_nonneg (fun _ ↦ sq_nonneg _)) hv)
  have init : P ≤ decode unit := by
    rw [dunit]
    exact potential_le_one S.law
  let step (acc j : ℤ) := min acc (max 0 (unit-div (mul (i.radius-i.radius*j/20) (i.radius-i.radius*j/20))
    (mulUp t t))+divUp v (mul (i.radius*j/20) (i.radius*j/20)))
  have loop (xs : List ℤ) (start : ℤ) (hin : P ≤ decode start) (hm : ∀ j ∈ xs, j ∈ splitFactors) :
      P ≤ decode (xs.foldl step start) := by
    induction xs generalizing start with
    | nil => exact hin
    | cons j xs ih =>
      apply ih _ _ (fun k hk ↦ hm k (List.mem_cons_of_mem _ hk))
      unfold step; rw [monotone_d.map_min]; exact le_min hin (H j (hm j List.mem_cons_self))
  have top := loop splitFactors unit init (fun _ h ↦ h)
  dsimp only
  rw [centered_seed_ball hL S,integral_smul_measure,ENNReal.toReal_ofReal S.mass_pos.le,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left top S.mass_pos.le

theorem Candidate.probe_maximum {i : Inputs} {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ} {k : ℤ}
    (C : Candidate i μ L) (bounds : ArcCosts i μ L) (period : trialFrequency*L=k*(2*π))
    (hK : i.curvature=3509148623108410) (b : Box) (t : ℤ) (ht : 0<t)
    (hr : 0 < decode i.radius) (dom : arcDomain i t=true)
    (htest : mulUp i.curvature (mulUp t t)<unit)
    (hpeak : (∫ x, circleWindow L (decode i.radius) (C.center:AddCircle L) x ∂μ) ≤ decode b.ph)
    (c : ℝ) :
    potential (μ.map (centeredCoordinate L C.center)) L (decode t) c ≤ decode (probeMaximum i b t) := by
  let ν := μ.map (centeredCoordinate L C.center)
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L C.center).aemeasurable).mpr inferInstance
  have ht' := (decoded_pos_iff _).mpr ht
  have peak := (centered_actual_peak μ C.maximum (c:AddCircle L)).trans hpeak
  unfold probeMaximum
  split_ifs with h
  · exact (probe_peak_small ht' (monotone_d h) ν _).trans peak
  · have hrt := monotone_d (le_of_not_ge h)
    have H := probe_peak_large hr hrt ν (c:AddCircle L)
    have cap := C.projected_arc bounds (c:AddCircle L) dom
    have hball : potential ν L (decode i.radius) c ≤ ν.real (circleBall L (c:AddCircle L) (decode t)) := by
      let B := circleBall L (c:AddCircle L) (decode t)
      have hB := circleBall_measurable L (c:AddCircle L) (decode t)
      have hw : Integrable (circleWindow L (decode i.radius) (c:AddCircle L)) ν :=
        (integrable_const (1:ℝ)).mono' (translated_circleWindow_continuous _ _ _).aestronglyMeasurable
          (Filter.Eventually.of_forall (circleWindow_abs_le _ _ _))
      have HH := integral_mono hw ((integrable_const (1:ℝ)).indicator hB) (fun x ↦ show _ ≤ B.indicator (fun _ ↦ (1:ℝ)) x by
        by_cases hx : x ∈ B
        · rw [indicator_of_mem hx]; exact max_le zero_le_one (sub_le_self _ (by positivity))
        · rw [indicator_of_notMem hx,circleWindow_off hr (hrt.trans (le_of_not_ge hx))])
      exact HH.trans_eq (by rw [integral_indicator hB,setIntegral_const,smul_eq_mul,mul_one])
    have hκ : 0 ≤ decode i.curvature := by rw [hK]; norm_num [decode,unit]
    have limit := ((mul_le_mul_of_nonneg_left (square_upper t) hκ).trans (mulUp_sound i.curvature (mulUp t t))).trans
      (monotone_d htest.le)
    rw [hK,dunit] at limit
    have U := physical_peak_upper ν (centered_fourier_caps period C.fourier _) period ht' limit c
    exact interpolation_round _ _ _ _ _ ht U peak cap hball (pow_le_pow_left₀ hr.le hrt 2) H

end DiffBases.Certificate
