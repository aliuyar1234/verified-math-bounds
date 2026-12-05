import DiffBases.ProbePayment
import DiffBases.ProbeInnerBound
import DiffBases.SeedOverlap

open MeasureTheory Set Real

namespace DiffBases.Certificate

private theorem fixed_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring
private theorem dunit : decode unit=1 := by norm_num [decode,unit]
private theorem monotone_d : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem probe_rejection {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x=1) {m L R : ℝ} {n : ℕ} (conf : LagConfiguration f m L n) (hn : n=1 ∨ n=2)
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    {i : Inputs} (scalar : ScalarBounds i m R n) (C : Candidate i (densityLaw f) L)
    (costs : ArcCosts i (densityLaw f) L) (hm : 0 ≤ m) (hr : 0 < R) (hr1 : R ≤ 39/1000)
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ decode i.deficit)
    (over : n=2 → ∀ {ρ : ℤ}, ρ ≤ 15*unit/1000 → ∀ k ∈ i.overlap,
      ((densityLaw f).map (centeredCoordinate L C.center)).real (overlapSet L (decode ρ)) ≤
      decode (overlapBound k C.box.lowerSeed (C.box.varianceBound i)))
    (frac mult : ℤ) (hw : C.witness=.probe frac mult) : False := by
  let μ := densityLaw f
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  let ν := μ.map (centeredCoordinate L C.center)
  let a := C.box.lowerSeed
  let up := C.box.upperSeed i
  let v := C.box.varianceBound i
  let b := C.box.capped i
  let q := probeValues i b a up v frac mult
  have dom := C.domain_eq
  rw [hw] at dom
  have D := probe_domain_facts dom
  change ProbeDomainFacts i q at D
  have box := domain_box_bounds dom
  have ha : 0 ≤ a := Int.ediv_nonneg (mul_nonneg box.1.le (by decide : 0 ≤ unit)) (by have H := box.2.2.1; omega)
  have hr' : 0 < decode i.radius := by rw [scalar.radius_eq]; exact hr
  have hR : decode i.radius ≤ 39/1000 := by rw [scalar.radius_eq]; exact hr1
  have hp := peak_sound C.seed i hr' rfl C.upper (by rw [scalar.extraCurve_eq]; decide) C.extra C.local_cost
  have encl := box_enclosures C.seed hr' C.contains box.2.2.1 hp C.seed_arc
  have hph : (∫ x, circleWindow L (decode i.radius) (C.center:AddCircle L) x ∂μ) ≤ decode b.ph := by
    change _ ≤ decode (min C.box.ph (peak i))
    rw [monotone_d.map_min]
    exact le_min ((le_div_iff₀ (by norm_num [unit] : (0:ℝ)<unit)).mpr C.contains.ph) hp
  have H := C.accepted_eq
  rw [hw] at H
  change probe i b a up v frac mult=true at H
  rw [probe_program] at H
  change (if mulUp i.curvature (mulUp q.t q.t) ≥ unit then false else
    if q.factor ≤ 0 then false else if q.radius≤q.rho || 2*(q.radius+q.t)≥398*unit/1000 then false else q.result i a v)=true at H
  split_ifs at H with h1 h2 h3; try contradiction
  have test := lt_of_not_ge h1
  have hpay := probe_payment hf hint hnn hi conf hn floor scalar C hm ((decoded_pos_iff _).mp hr').le hδ b a up v frac mult
    ha encl.lower encl.variance D
  let target := 1-2*m+4*m*decode q.t/3
  let charge := decode q.coefficient*decode i.deficit
  let B := circleBall L 0 (decode q.radius)
  let inner := ∫ x in B, potential ν L (decode q.t) x ∂ν
  have htarget : decode q.target ≤ target := probe_target_sound scalar D.t_pos.le
  obtain ⟨k,period⟩ := conf.frequency
  have v0 : 0 ≤ C.seed.variance := C.seed.variance_eq.symm ▸ integral_nonneg (fun _ ↦ sq_nonneg _)
  have hρ := (convolution_parameters q.t a v D.t_pos ha encl.lower v0 encl.variance).1
  have hbase := baseline_rate_sound i q.rho q.factor (by rw [scalar.periodFactor]; positivity)
    ((decoded_pos_iff _).mp hρ).le D.factor_pos scalar.floor_le
  change 0 < decode q.rho at hρ
  have hf0 : (0:ℝ) ≤ i.factor := by rw [scalar.periodFactor]; positivity
  have he := (decoded_pos_iff _).mpr D.factor_pos
  have hb : 0 ≤ decode q.baseline := (show 0 ≤ 4*i.factor*m*decode q.rho/(3*decode q.factor) by
    positivity).trans hbase
  have no := q.no_contradiction i a v (by
    apply charge_comparison q a q.baseline 0 i.deficit htarget
    apply probe_inner_bound C costs period conf.period_pos scalar.curvature_eq hr' hR b a up v frac mult ha encl.lower
      encl.upper encl.variance D hph test hb (show (0:ℝ) ≤ decode 0 by norm_num [decode])
    simpa only [add_zero] using hpay.1) (by
    intro fac small p hin
    have n2 : n=2 := by rw [scalar.periodFactor] at fac; exact_mod_cast fac
    have hh := rounded_half q.baseline
    have hh0 : 0 ≤ decode ((q.baseline+1)/2) := (div_nonneg hb (by norm_num)).trans hh
    apply charge_comparison q a ((q.baseline+1)/2) (overlapBound p a v) i.deficit htarget
    apply probe_inner_bound C costs period conf.period_pos scalar.curvature_eq hr' hR b a up v frac mult ha encl.lower
      encl.upper encl.variance D hph test hh0 (over n2 small p hin)
    exact hpay.2 n2)
  exact Bool.noConfusion (H.symm.trans no)

theorem line_probe_rejection {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x=1) (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), 4000000/9737931 ≤ correlation f z)
    (j : Fin 50) (scalar : ScalarBounds (lineEntry j).1 (4000000/9737931) (11/1000) 2)
    (hz : amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (795527230409/125000000000000000))
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f (4000000/9737931) z) ≤ decode (lineEntry j).1.deficit)
    (C : Candidate (lineEntry j).1 (densityLaw f) shortPeriod) (frac mult : ℤ) (hw : C.witness=.probe frac mult) : False := by
  apply probe_rejection hf hint hnn hi (line_lag_configuration f _) (Or.inr rfl) floor scalar C
    (line_arc_costs hf hint hnn hi floor j scalar hδ C.fourier) (by norm_num) (by norm_num) (by norm_num) hδ _ frac mult hw
  intro _ ρ small p hin
  rw [centered_overlap_mass]
  have dom := C.domain_eq
  rw [hw] at dom
  have B := domain_box_bounds dom
  have ha : 0 ≤ C.box.lowerSeed := Int.ediv_nonneg (mul_nonneg B.1.le (by decide : 0 ≤ unit)) (by have H := B.2.2.1; omega)
  have hr : 0 < decode (lineEntry j).1.radius := by rw [scalar.radius_eq]; norm_num
  have hp := peak_sound C.seed _ hr rfl C.upper (by rw [scalar.extraCurve_eq]; decide) C.extra C.local_cost
  have E := box_enclosures C.seed hr C.contains B.2.2.1 hp C.seed_arc
  apply seed_overlap_bound hf hint hnn hi floor j hz C.seed (by rw [scalar.radius_eq]; norm_num) _ ha E.lower E.variance p hin
  exact (monotone_d small).trans (by norm_num [decode,unit])

theorem diameter_probe_rejection {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x=1) (support : Function.support f ⊆ Icc (0:ℝ) (1001/1000))
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), 10000/24347 ≤ correlation f z)
    (j : Fin 50) (scalar : ScalarBounds (diameterEntry j).1 (10000/24347) (39/1000) 1)
    (hz : amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (11949294500179/125000000000000000))
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f (10000/24347) z) ≤ decode (diameterEntry j).1.deficit)
    (C : Candidate (diameterEntry j).1 (densityLaw f) (2*shortPeriod)) (frac mult : ℤ)
    (hw : C.witness=.probe frac mult) : False := by
  apply probe_rejection hf hint hnn hi (diameter_lag_configuration support _) (Or.inl rfl) floor scalar C
    (diameter_arc_costs hf hint hnn hi support floor j scalar hz hδ C.fourier) (by norm_num) (by norm_num) (by norm_num) hδ _ frac mult hw
  intro h; contradiction

end DiffBases.Certificate
