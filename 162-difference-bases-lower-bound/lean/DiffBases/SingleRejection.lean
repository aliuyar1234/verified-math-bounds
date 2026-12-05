import DiffBases.SingleProgram
import DiffBases.SingleInnerBound
import DiffBases.SinglePayment
import DiffBases.ProbeRejection

open MeasureTheory Set Real

namespace DiffBases.Certificate

private theorem fixed_add (a b : ℤ) : decode (a+b)=decode a+decode b := by unfold decode; push_cast; ring
private theorem fixed_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring
private theorem monotone_d : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
private theorem strict_d : StrictMono decode := by
  intro a b h; unfold decode unit; exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)
private theorem int_of_decoded {a b : ℤ} (h : decode a ≤ decode b) : a ≤ b := by
  by_contra! h'
  exact (not_lt_of_ge h) (strict_d h')
private theorem peak_le_upper (i : Inputs) : peak i ≤ i.upper := by
  unfold peak
  dsimp only
  split_ifs <;> omega

private theorem single_comparison (i : Inputs) (b : Box) (a v : ℤ) (sl : Slope) (h J : ℤ)
    {inside total overlap target : ℝ} (ht : decode i.target ≤ target)
    (dom : SingleDomainFacts i b sl (singleValues i b a v sl)) (hk : i.upper < sl.value)
    (hh : 0 ≤ h) (hph : h ≤ b.ph) (hJ : overlap ≤ decode J)
    (cap : total ≤ decode (concentric i a v sl.radius))
    (first : inside ≤ decode i.upper*total-decode sl.value*(total-decode i.upper))
    (second : inside ≤ decode b.ph*total-decode (singleValues i b a v sl).credit)
    (pay : target ≤ inside+decode h*(1-total+overlap)+decode (mulUp i.deficit (singleValues i b a v sl).coefficient)) :
    i.target ≤ (singleValues i b a v sl).rhs i b h J := by
  let q := singleValues i b a v sl
  let fee := mulUp i.deficit q.coefficient
  let I := target-decode fee-decode h*decode J
  have H := mul_le_mul_of_nonneg_left hJ ((decoded_nonneg_iff _).mpr hh)
  change target ≤ inside+decode h*(1-total+overlap)+decode fee at pay
  have H' := single_rhs_sound i.upper b.ph sl.value q.credit (concentric i a v sl.radius) h fee cap hh hph hk dom.denominator
    (I:=I) (by dsimp [I]; linarith) (by dsimp [I]; linarith)
  change I+decode fee ≤ decode (h+mulUp (b.ph-h) q.near+fee-q.credit) at H'
  apply int_of_decoded
  change decode i.target ≤ decode (h+mulUp (b.ph-h) q.near+mulUp h J+fee-q.credit)
  rw [fixed_sub,fixed_add,fixed_add,fixed_add] 
  rw [fixed_sub,fixed_add,fixed_add] at H'
  dsimp only [I] at H'
  linarith [mulUp_sound h J]

theorem single_rejection {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x=1) {m L R : ℝ} {n : ℕ} (conf : LagConfiguration f m L n) (hn : n=1 ∨ n=2)
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    {i : Inputs} (scalar : ScalarBounds i m R n) (C : Candidate i (densityLaw f) L)
    (costs : ArcCosts i (densityLaw f) L) (hm : 0 ≤ m) (hr : 1/1000 ≤ R) (hr1 : R ≤ 39/1000) (hr2 : 0 < mul i.radius i.radius)
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ decode i.deficit)
    (slope : ∀ s ∈ i.slopes, SlopeValid i s)
    (over : n=2 → ∀ {ρ : ℤ}, ρ ≤ 15*unit/1000 → ∀ k ∈ i.overlap,
      ((densityLaw f).map (centeredCoordinate L C.center)).real (overlapSet L (decode ρ)) ≤
      decode (overlapBound k C.box.lowerSeed (C.box.varianceBound i)))
    (index : ℕ) (hw : C.witness=.single index) : False := by
  let μ := densityLaw f
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  let ν := μ.map (centeredCoordinate L C.center)
  let a := C.box.lowerSeed
  let v := C.box.varianceBound i
  let b := C.box.capped i
  have D := C.domain_eq; rw [hw] at D
  obtain ⟨sl,hsl,dom⟩ := single_domain_facts D
  have box := domain_box_bounds D
  let q := singleValues i b a v sl
  change SingleDomainFacts i b sl q at dom
  have valid := slope sl (List.mem_of_getElem? hsl)
  have ha : 0 ≤ a := Int.ediv_nonneg (mul_nonneg box.1.le (by decide : 0 ≤ unit)) (by have H := box.2.2.1; omega)
  have hR : decode i.radius ≤ 39/1000 := by rw [scalar.radius_eq]; exact hr1
  have hmin : 1/1000 ≤ decode i.radius := by rw [scalar.radius_eq]; exact hr
  have hr' : 0 < decode i.radius := by linarith
  have Upos : 0 < decode i.upper := by
    have H := (div_le_iff₀ (by norm_num [unit] : (0:ℝ)<unit)).mpr C.contains.pl
    exact (((decoded_pos_iff _).mpr box.1).trans_le H).trans_le C.upper
  have hp := peak_sound C.seed i hr' rfl C.upper (by rw [scalar.extraCurve_eq]; decide) C.extra C.local_cost
  have E := box_enclosures C.seed hr' C.contains box.2.2.1 hp C.seed_arc
  have hph : (∫ x, circleWindow L (decode i.radius) (C.center:AddCircle L) x ∂μ) ≤ decode b.ph := by
    change _ ≤ decode (min C.box.ph (peak i)); rw [monotone_d.map_min]
    exact le_min ((le_div_iff₀ (by norm_num [unit] : (0:ℝ)<unit)).mpr C.contains.ph) hp
  have hphU : b.ph ≤ i.upper := (min_le_right _ _).trans (peak_le_upper i)
  have xBox : C.seed.relativeVariance ∈ Icc (decode b.xl) (decode b.xh) :=
    ⟨(div_le_iff₀ (by norm_num [unit] : (0:ℝ)<unit)).mpr C.contains.xl,(le_div_iff₀ (by norm_num [unit] : (0:ℝ)<unit)).mpr C.contains.xh⟩
  obtain ⟨k,period⟩ := conf.frequency
  obtain ⟨first,second⟩ := single_inner_estimates C period conf.period_pos scalar.curvature_eq hr' hR b a v sl valid Upos dom ha
    E.lower box.2.1 xBox hph (monotone_d hphU)
  let B := circleBall L 0 (decode sl.radius)
  let J := overlapSet L (decode q.rho)
  let inside := ∫ x in B, potential ν L (decode i.radius) x ∂ν
  let target := 1-2*m+4*m*decode i.radius/3
  have ht : decode i.target ≤ target := by dsimp [target]; rw [scalar.radius_eq]; exact scalar.target_le
  have pay := single_payment hf hint hnn hi conf hn floor scalar C costs hm hmin hR hr2 hδ b a v sl ha E.lower E.variance hph dom
  have cap := C.projected_concentric (by linarith [conf.period_pos] : 0<L) costs dom.arc_s dom.rs ha E.lower E.variance
  have v0 : 0 ≤ C.seed.variance := C.seed.variance_eq.symm ▸ integral_nonneg (fun _ ↦ sq_nonneg _)
  have hρ := (convolution_parameters i.radius a v ((decoded_pos_iff _).mp hr') ha E.lower v0 E.variance).1
  change 0<decode q.rho at hρ
  have he := (decoded_pos_iff _).mpr dom.factor_pos
  have num := baseline_rate_sound i q.rho q.factor (by rw [scalar.periodFactor]; positivity)
    ((decoded_pos_iff _).mp hρ).le dom.factor_pos scalar.floor_le
  have fac0 : (0:ℝ) ≤ i.factor := by rw [scalar.periodFactor]; positivity
  have hbase : 0 ≤ decode q.baseline := (show 0 ≤ 4*i.factor*m*decode q.rho/(3*decode q.factor) by positivity).trans num
  have hbph : 0 ≤ decode b.ph := (integral_nonneg (μ:=μ) (fun x ↦ show 0 ≤ circleWindow L (decode i.radius) (C.center:AddCircle L) x from le_max_left _ _)).trans hph
  have contradictionTest := q.no_contradiction i b a v (by
    have base := single_comparison i b a v sl q.base 0 ht dom valid.1
      (le_min ((decoded_nonneg_iff _).mp hbase) ((decoded_nonneg_iff _).mp hbph)) (min_le_right _ _)
      (show (0:ℝ) ≤ decode 0 by norm_num [decode]) cap first second (by simpa only [add_zero] using pay.1)
    simpa only [SingleValues.rhs,show mulUp q.base 0=0 by simp [mulUp],add_zero] using base) (by
      intro fac small limited p hp'
      have n2 : n=2 := by rw [scalar.periodFactor] at fac; exact_mod_cast fac
      have hh := (div_nonneg hbase (by norm_num : (0:ℝ)≤2)).trans (rounded_half q.baseline)
      exact single_comparison i b a v sl _ _ ht dom valid.1 ((decoded_nonneg_iff _).mp hh) limited (over n2 small p hp')
        cap first second (pay.2 n2))
  have H := C.accepted_eq
  rw [hw] at H
  simp only [accepted,hsl] at H
  change single i b a v sl=true at H
  rw [single_program] at H
  change (if min q.factor q.nextFactor ≤ 0 || sl.radius ≤ q.rho then false else q.result i b a v)=true at H
  split_ifs at H with h
  exact Bool.noConfusion (H.symm.trans contradictionTest)

end DiffBases.Certificate
