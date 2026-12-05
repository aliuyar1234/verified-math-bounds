import DiffBases.ArcLaws
import DiffBases.ArcSoundness
import DiffBases.ReplayDomain

open Real Set MeasureTheory

namespace DiffBases.Certificate

theorem decoded_nonneg_iff (z : ℤ) : 0 ≤ decode z ↔ 0 ≤ z := by
  unfold decode unit
  change 0 ≤ (z:ℝ)/100000000000000 ↔ _
  constructor
  · intro h
    have H := (le_div_iff₀ (by norm_num : (0:ℝ)<100000000000000)).mp h
    simp only [zero_mul] at H
    exact_mod_cast H
  · intro h; positivity

theorem decoded_pos_iff (z : ℤ) : 0 < decode z ↔ 0 < z := by
  unfold decode unit
  exact (div_pos_iff_of_pos_right (by norm_num)).trans Int.cast_pos

theorem pair_moment_bound {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) {m L : ℝ} {k : ℤ} {i : Inputs}
    (hm : 0 ≤ m) (hfloor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    (hperiod : trialFrequency*L=k*(2*π)) (hL : 1398/1000 ≤ L)
    (hangle : decode i.angle=trialFrequency) (hmass : m ≤ decode i.mass)
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ decode i.deficit)
    {s : ℤ} (hs : 0 < s) (hsmall : 2*s < 398*unit/1000) (hdom : 0 < dist i (2*s)) :
    (∫ p : ℝ×ℝ, lagMoment L (2*decode s) (p.2-p.1) ∂(densityLaw f).prod (densityLaw f)) ≤ decode (moment i s) := by
  have hr := (decoded_pos_iff _).mpr hs
  have hsm : 2*decode s < 398/1000 := by
    norm_num [unit] at hsmall
    have H : (2:ℝ)*s < 39800000000000 := by exact_mod_cast hsmall
    unfold decode unit; linarith
  have hπ : trialFrequency*(2*decode s) ≤ π := by unfold trialFrequency; linarith [pi_gt_d20]
  have hcos : 0 < 1-cos (trialFrequency*(2*decode s)) := by
    have hz : 0 < trialFrequency*(2*decode s) := mul_pos trialFrequency_pos (by linarith)
    have H := strictAntiOn_cos (show 0 ∈ Icc (0:ℝ) π from ⟨le_rfl,pi_pos.le⟩) ⟨hz.le,hπ⟩ hz
    simpa using sub_pos.mpr H
  have hD : 0 ≤ ∫ z, (1-cos (trialFrequency*z))*excess f m z :=
    integral_nonneg_of_ae ((excess_nonneg hnn hfloor).mono fun _ hz ↦ mul_nonneg (sub_nonneg.mpr (cos_le_one _)) hz)
  have he : decode (2*s) = 2*decode s := by unfold decode; push_cast; ring
  have H := moment_sound i hs.le ((decoded_nonneg_iff _).mp (hm.trans hmass))
    ((decoded_nonneg_iff _).mp (hD.trans hδ)) ((decoded_nonneg_iff _).mp (hangle.symm ▸ trialFrequency_pos.le)) hdom
    (by simpa only [he,hangle] using hπ)
  rw [hangle] at H
  have A := short_lag_moment hf hint hnn hfloor (L:=L) (R:=2*decode s) (by linarith) (by linarith)
    (by linarith) trialFrequency_pos hπ hperiod hcos
  apply A.trans
  apply le_trans _ H
  have hd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (sq_nonneg (2*decode s))) hcos.le
  have hm' := mul_le_mul_of_nonneg_right hmass (pow_nonneg hr.le 3)
  linarith

/-- The arithmetic arc cap bounds the actual mass of any translated arc
given its tested local cap at the barycenter. Large radii use total mass. -/
theorem physical_arc_bound {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {m L : ℝ} {k : ℤ} {i : Inputs}
    (hm : 0 ≤ m) (hfloor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    (hperiod : trialFrequency*L=k*(2*π)) (hL : 1398/1000 ≤ L)
    (hangle : decode i.angle=trialFrequency) (hmass : m ≤ decode i.mass)
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ decode i.deficit)
    (hfourier : FourierCaps (densityLaw f) i) (hk : i.curvature=3509148623108410)
    (he : i.extraCurve=4136821135643092) {s : ℤ} (hdom : arcDomain i s = true) (c : ℝ)
    (hloc : ∀ b, |b| ≤ decode s → (∫ x in centeredArc L c (decode s), centeredCoordinate L c x-b ∂densityLaw f)=0 →
      0 < (densityLaw f).real (centeredArc L c (decode s)) → decode s ≤ 15/100 → i.localCaps ≠ [] →
      ∃ q ∈ i.localCaps, 0 ≤ q.curve ∧ (densityLaw f).real (centeredArc L c (decode s))-
        decode q.curve*(∫ x in centeredArc L c (decode s), (centeredCoordinate L c x-b)^2 ∂densityLaw f) ≤ decode q.upper)
    (hzero : 0 ≤ arc i s) :
    (densityLaw f).real (centeredArc L c (decode s)) ≤ decode (arc i s) := by
  let μ := densityLaw f
  let B := centeredArc L c (decode s)
  let a := μ.real B
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  have ha : 0 ≤ a := measureReal_nonneg
  by_cases haz : a=0
  · change a ≤ _
    rw [haz]
    exact (decoded_nonneg_iff _).mpr hzero
  have hpos := lt_of_le_of_ne ha (Ne.symm haz)
  have ha1 : a ≤ 1 := (measureReal_mono (μ:=μ) (subset_univ B)).trans_eq (probReal_univ (μ:=μ))
  simp only [arcDomain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hdom
  have hr := (decoded_pos_iff _).mpr hdom.1
  obtain ⟨b,hb,hmean⟩ := arc_barycenter μ (by linarith : 0 < L) hr.le hpos
  let M := ∫ x in B, (centeredCoordinate L c x-b)^2 ∂μ
  let w := M/a
  have hM : 0 ≤ M := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hw : w*a=M := div_mul_cancel₀ _ haz
  have rearrange (K : ℝ) : a*(1-K*w) = a-K*M := by rw [← hw]; ring
  apply arc_sound i s (w:=w) ha ha1
  · intro hsmall
    have hd := hdom.2.resolve_left (by omega)
    have hs : 2*decode s < 398/1000 := by
      norm_num [unit] at hsmall
      have H : (2:ℝ)*s < 39800000000000 := by exact_mod_cast hsmall
      unfold decode unit; linarith
    have A := arc_internal_moment μ hr (by linarith : 2*decode s ≤ L/2) hmean
    have H := A.trans (pair_moment_bound hf hint hnn hm hfloor hperiod hL hangle hmass hδ hdom.1 hsmall hd)
    change 2*a*M ≤ _ at H
    obtain ⟨C,E⟩ := harmonic_arc_estimates i μ hfourier (by linarith : 0 < L) hperiod hk he c (decode s) b
    change a-decode i.curvature*M ≤ _ at C
    change a-decode i.extraCurve*M ≤ _ at E
    refine ⟨(decoded_nonneg_iff _).mp ((mul_nonneg (by positivity) hM).trans H),?_,by omega,
      (rearrange _).trans_le C,by omega,(rearrange _).trans_le E⟩
    calc 2*a^2*w = 2*a*(w*a) := by ring
         _ ≤ _ := by rwa [hw]
  · intro _ hsmall hnil
    have hs : decode s ≤ 15/100 := by
      norm_num [unit] at hsmall
      have H : (s:ℝ) ≤ 15000000000000 := by exact_mod_cast hsmall
      unfold decode unit; linarith
    obtain ⟨q,hq,hk,hC⟩ := hloc b hb hmean hpos hs hnil
    exact ⟨q,hq,hk,(rearrange _).trans_le hC⟩

end DiffBases.Certificate
