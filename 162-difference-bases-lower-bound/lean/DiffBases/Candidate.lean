import DiffBases.PhysicalArc
import DiffBases.ProjectedCaps
import DiffBases.ProjectedSupport
import DiffBases.SeedProjection
import DiffBases.DomainResults

open MeasureTheory Set Real

namespace DiffBases.Certificate

/-- A tested leaf together with the actual physical law, its maximizing
seed and the coordinates contained in the tested rectangle. -/
structure Candidate (i : Inputs) (μ : Measure ℝ) (L : ℝ) where
  center : ℝ
  maximum : PeakInputs i μ L (center:AddCircle L)
  fourier : FourierCaps μ i
  seed : SeedState (μ.map (centeredCoordinate L center)) (decode i.radius)
    (∫ x, circleWindow L (decode i.radius) (center:AddCircle L) x ∂μ)
  seed_arc : seed.mass ≤ decode (arc i i.radius)
  upper : (∫ x, circleWindow L (decode i.radius) (center:AddCircle L) x ∂μ) ≤ decode i.upper
  extra : seed.mass*(1-decode i.extraCurve*seed.variance) ≤ decode i.extra
  local_cost : i.localCaps ≠ [] → ∃ q ∈ i.localCaps, 0 ≤ q.curve ∧
    seed.mass*(1-decode q.curve*seed.variance) ≤ decode q.upper
  box : Box
  witness : Witness
  contains : box.Contains ((∫ x, circleWindow L (decode i.radius) (center:AddCircle L) x ∂μ)*unit)
    (seed.relativeVariance*unit)
  accepted_eq : accepted i box witness = true
  domain_eq : witnessDomain i box witness = true

private def seedChecks (i : Inputs) : Bool := 0 < i.seedLow && 0 < dist i (2*i.radius) &&
  i.localCaps.all (fun c ↦ 0 ≤ c.curve)

private theorem line_seed_checks : lineBranches.all (fun b ↦ seedChecks b.1) = true := by decide +kernel
private theorem diameter_seed_checks : diameterBranches.all (fun b ↦ seedChecks b.1) = true := by decide +kernel

private theorem seed_candidate {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {m L r : ℝ} {M k : ℤ} {i : Inputs}
    (hm : 0 ≤ m) (hfloor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    (hperiod : trialFrequency*L=k*(2*π)) (hL : 1398/1000 ≤ L)
    (hr : 0 < r) (hrsmall : r ≤ 39/1000) (hs : ScalarBounds i m r M)
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ decode i.deficit)
    (hfourier : FourierCaps (densityLaw f) i) {center : AddCircle L} (peakI : PeakInputs i (densityLaw f) L center)
    (guard : guards i = true) (seedC : seedChecks i = true)
    (localI : ∀ c b, |b| ≤ decode i.radius →
      (∫ x in centeredArc L c (decode i.radius), centeredCoordinate L c x-b ∂densityLaw f)=0 →
      0 < (densityLaw f).real (centeredArc L c (decode i.radius)) → decode i.radius ≤ 15/100 → i.localCaps ≠ [] →
      ∃ q ∈ i.localCaps, (densityLaw f).real (centeredArc L c (decode i.radius))-
        decode q.curve*(∫ x in centeredArc L c (decode i.radius), (centeredCoordinate L c x-b)^2 ∂densityLaw f) ≤ decode q.upper)
    (locate : ∀ p x : ℝ, decode i.seedLow ≤ p → p ≤ decode i.upper → 0 ≤ x → x ≤ 1 →
      p ≤ decode (arc i i.radius)*(1-x) → 2*p^2*(decode i.radius)^2*x ≤ decode (moment i i.radius) →
      ∃ (q : Box) (w : Witness), q.Contains (p*unit) (x*unit) ∧ accepted i q w = true ∧ witnessDomain i q w = true) :
    Nonempty (Candidate i (densityLaw f) L) := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective center
  let μ := densityLaw f
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  let t := decode i.radius
  let p := ∫ x, circleWindow L t (c:AddCircle L) x ∂μ
  let B := centeredArc L c t
  have ht : 0 < t := by simpa only [t,hs.radius_eq] using hr
  have ht' : t ≤ 39/1000 := by simpa only [t,hs.radius_eq] using hrsmall
  simp only [seedChecks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at seedC
  simp only [guards,Bool.and_eq_true,decide_eq_true_eq] at guard
  have hp : 0 < p := ((decoded_pos_iff _).mpr seedC.1.1).trans_le peakI.lower
  obtain ⟨S⟩ := seed_at_maximum μ (by linarith : 0 < L) ht peakI.maximum hp
  obtain ⟨hA,h0,hV⟩ := seed_projection S
  have hsmall : 2*i.radius < 398*unit/1000 := by
    change (i.radius:ℝ)/(unit:ℝ) ≤ _ at ht'
    norm_num [unit] at ht' ⊢
    have H : (2:ℝ)*i.radius < 39800000000000 := by linarith
    exact_mod_cast H
  have hdom : arcDomain i i.radius = true := by
    simp only [arcDomain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    exact ⟨(decoded_pos_iff _).mp ht,Or.inr seedC.1.2⟩
  have hcap := physical_arc_bound hf hint hnn hi hm hfloor hperiod hL hs.angle_eq hs.floor_le hδ
    hfourier hs.curvature_eq hs.extraCurve_eq hdom c (by
      intro b hb hmean hpos hsmall hnil
      obtain ⟨q,hq,H⟩ := localI c b hb hmean hpos hsmall hnil
      exact ⟨q,hq,seedC.2 q hq,H⟩) guard.1.2.le
  have hvar := arc_internal_moment μ (c:=c) (b:=0) ht (by linarith : 2*t ≤ L/2) (by simpa using h0)
  simp only [sub_zero] at hvar
  have hpair := hvar.trans (pair_moment_bound hf hint hnn hm hfloor hperiod hL hs.angle_eq hs.floor_le hδ
    ((decoded_pos_iff _).mp ht) hsmall seedC.1.2)
  change 2*μ.real B*(∫ x in B, (centeredCoordinate L c x)^2 ∂μ) ≤ _ at hpair
  rw [hA,hV] at hpair
  have hrel : t^2*S.relativeVariance=S.variance := by rw [S.relative_eq]; field_simp [ht.ne']
  have hpA : p ≤ S.mass := S.peak_eq.trans_le (by nlinarith [mul_nonneg S.mass_pos.le S.relative_nonneg])
  have hupper := physical_peak_upper μ hfourier hperiod ht (by
    norm_num [decode,unit]
    nlinarith [sq_nonneg t,mul_self_le_mul_self ht.le ht']) c
  rw [hA] at hcap
  have H := locate p S.relativeVariance peakI.lower hupper S.relative_nonneg S.relative_le_one
    (S.peak_eq.trans_le (mul_le_mul_of_nonneg_right hcap (sub_nonneg.mpr S.relative_le_one)))
    (by
      have hh := pow_le_pow_left₀ hp.le hpA 2
      have hR := mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg t) S.relative_nonneg)
      change 2*p^2*t^2*S.relativeVariance ≤ _
      nlinarith [hrel,hpair,show S.mass^2*(t^2*S.relativeVariance)=S.mass^2*S.variance by rw [hrel]])
  obtain ⟨q,w,hq,hw,hd⟩ := H
  have extra := (harmonic_arc_estimates i μ hfourier (by linarith : 0 < L) hperiod
    hs.curvature_eq hs.extraCurve_eq c t 0).2
  simp only [sub_zero] at extra
  rw [hA,hV] at extra
  refine ⟨⟨c,peakI,hfourier,S,hcap,hupper,by linarith,?_,q,w,hq,hw,hd⟩⟩
  intro hn
  have hh : 0 < μ.real B := by rw [show μ.real B=S.mass from hA]; exact S.mass_pos
  obtain ⟨q,hq,hhq⟩ := localI c 0 (by simpa using ht.le) (by simpa using h0) hh (by linarith) hn
  simp only [sub_zero] at hhq
  rw [hA,hV] at hhq
  exact ⟨q,hq,seedC.2 q hq,by linarith⟩

theorem line_candidate {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {m : ℝ} (hm : 4000000/9737931 ≤ m)
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z) :
    ∃ j : Fin 50, ScalarBounds (lineEntry j).1 (4000000/9737931) (11/1000) 2 ∧
      amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (795527230409/125000000000000000) ∧
      (∫ z, (1-cos (trialFrequency*z))*excess f (4000000/9737931) z) ≤ decode (lineEntry j).1.deficit ∧
      Nonempty (Candidate (lineEntry j).1 (densityLaw f) shortPeriod) := by
  obtain ⟨j,c,F,P,hs,hz,hδ⟩ := line_full_peak_inputs hf hint hnn hi hm floor
  have member : lineEntry j ∈ lineBranches := List.getElem_mem ..
  have hL : 1398/1000 ≤ shortPeriod := by unfold shortPeriod; linarith [trialPeriod.1]
  have hperiod : trialFrequency*shortPeriod=(1:ℤ)*(2*π) := by unfold shortPeriod; field_simp [trialFrequency_pos.ne']; norm_num
  have hfloor := floor.mono (fun _ h ↦ hm.trans h)
  refine ⟨j,hs,hz,hδ,seed_candidate hf hint hnn hi (by norm_num) hfloor hperiod hL (by norm_num) (by norm_num) hs hδ F P
    (List.all_eq_true.mp line_guards _ member) (List.all_eq_true.mp line_seed_checks _ member) ?_ (fun _ _ ↦ line_witness_at j)⟩
  intro c b hb _ _ ht hn
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hn
  exact ⟨q,hq,line_local_law hf hint hnn hi hfloor j q hq ht hb⟩

theorem diameter_candidate {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    (support : Function.support f ⊆ Icc (0:ℝ) (1001/1000)) {m : ℝ} (hm : 10000/24347 ≤ m)
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z) :
    ∃ j : Fin 50, ScalarBounds (diameterEntry j).1 (10000/24347) (39/1000) 1 ∧
      amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (11949294500179/125000000000000000) ∧
      (∫ z, (1-cos (trialFrequency*z))*excess f (10000/24347) z) ≤ decode (diameterEntry j).1.deficit ∧
      Nonempty (Candidate (diameterEntry j).1 (densityLaw f) (2*shortPeriod)) := by
  obtain ⟨j,c,F,P,hs,hz,hδ⟩ := diameter_full_peak_inputs hf hint hnn hi support hm floor
  have member : diameterEntry j ∈ diameterBranches := List.getElem_mem ..
  have hL : 1398/1000 ≤ 2*shortPeriod := by unfold shortPeriod; linarith [trialPeriod.1]
  have hperiod : trialFrequency*(2*shortPeriod)=(2:ℤ)*(2*π) := by unfold shortPeriod; field_simp [trialFrequency_pos.ne']; ring
  have hfloor := floor.mono (fun _ h ↦ hm.trans h)
  refine ⟨j,hs,hz,hδ,seed_candidate hf hint hnn hi (by norm_num) hfloor hperiod hL (by norm_num) (by norm_num) hs hδ F P
    (List.all_eq_true.mp diameter_guards _ member) (List.all_eq_true.mp diameter_seed_checks _ member) ?_ (fun _ _ ↦ diameter_witness_at j)⟩
  intro c b _ hb hpos ht _
  exact diameter_local_law hf hint hnn hi support hfloor j hz ht hpos hb

end DiffBases.Certificate
