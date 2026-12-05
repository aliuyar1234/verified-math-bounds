import DiffBases.SeedLower
import DiffBases.KernelCurvature
import DiffBases.SlopeSoundness

open MeasureTheory Real Set

namespace DiffBases.Certificate

noncomputable def shortPeriod : ℝ := 2*π/trialFrequency

private theorem period_pos : 0 < shortPeriod := div_pos (by positivity) trialFrequency_pos
private theorem period_width : 1398/1000 < shortPeriod := by unfold shortPeriod; linarith [trialPeriod.1]
private theorem freq_period : trialFrequency*shortPeriod = 2*π := by
  dsimp [shortPeriod]; field_simp [trialFrequency_pos.ne']

private def rootDen (i : Inputs) := decide (0 < dist i i.radius)
private theorem line_den : (lineBranches.all fun b ↦ rootDen b.1) = true := by decide +kernel
private theorem diameter_den : (diameterBranches.all fun b ↦ rootDen b.1) = true := by decide +kernel

private theorem seed_round {i : Inputs} {p m r D : ℝ} {M : ℤ} (hs : ScalarBounds i m r M)
    (hden : 0 < dist i i.radius) (hD : 0 ≤ D) (hδ : D ≤ decode i.deficit)
    (hr : 0 ≤ i.radius) (hπ : trialFrequency*r ≤ π)
    (hmean : 1-2*m+4*m*r/3-D/(1-cos (trialFrequency*r)) ≤ p) : decode i.seedLow ≤ p := by
  have ha : 0 ≤ i.angle := by
    have H := hs.angle_eq.symm ▸ trialFrequency_pos.le
    unfold decode unit at H
    exact_mod_cast nonneg_of_mul_nonneg_left (show 0 ≤ (i.angle:ℝ)*(1/100000000000000) by linarith) (by norm_num : (0:ℝ)<1/100000000000000)
  have H := dist_sound i hr ha (by simpa only [hs.angle_eq,hs.radius_eq] using hπ)
  rw [hs.angle_eq,hs.radius_eq] at H
  have hpos : 0 < decode (dist i i.radius) := by
    unfold decode unit; exact div_pos (by exact_mod_cast hden) (by norm_num)
  have q := (div_le_div_of_nonneg_left hD hpos H).trans
    ((div_le_div_of_nonneg_right hδ hpos.le).trans (divUp_sound _ _ hden))
  have e : decode i.seedLow = decode i.target - decode (divUp i.deficit (dist i i.radius)) := by
    rw [hs.seed_eq]; unfold decode; push_cast; ring
  linarith [hs.target_le]

private theorem excess_outside {f : ℝ → ℝ} {d z m : ℝ} (hd : 1 ≤ d)
    (hs : Function.support f ⊆ Icc (0:ℝ) d) (hz : d < |z|) : excess f m z = 0 := by
  have hpair (x : ℝ) : f x * f (x+z) = 0 := by
    by_cases h : f x = 0
    · simp [h]
    have h1 := hs (show x ∈ Function.support f from h)
    have h2 : f (x+z) = 0 := by
      by_contra hn
      have h2 := hs (show x+z ∈ Function.support f from hn)
      exact (not_le_of_gt hz) (abs_le.mpr ⟨by linarith [h1.2,h2.1],by linarith [h1.1,h2.2]⟩)
    simp [h2]
  have hz' : z ∉ Icc (-1:ℝ) 1 := fun hh ↦ (not_le_of_gt hz) ((abs_le.mpr hh).trans hd)
  simp [excess,correlation,hpair,hz']

/-- Both the affine branch and the maximum used for replay belong to this
density. The other fixed-frequency polynomial provides a second uniform cap. -/
structure PeakInputs (i : Inputs) (μ : Measure ℝ) (L : ℝ) (c : AddCircle L) : Prop where
  maximum : ∀ b : AddCircle L, (∫ x, circleWindow L (decode i.radius) b x ∂μ) ≤
    ∫ x, circleWindow L (decode i.radius) c x ∂μ
  lower : decode i.seedLow ≤ ∫ x, circleWindow L (decode i.radius) c x ∂μ

private theorem peak_from_loss {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {i : Inputs} {m r L : ℝ} {M : ℤ}
    (hs : ScalarBounds i m r M) (hden : 0 < dist i i.radius)
    (hr : 0 < r) (hr1 : r ≤ 1) (hL : 1+r ≤ L) (hrπ : trialFrequency*r ≤ π)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f t)
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ decode i.deficit)
    (hloss : ∀ᵐ z ∂volume, ((1-cos (trialFrequency*r))*(1-circleWindow L r 0 z))*excess f m z ≤
      (1-cos (trialFrequency*z))*excess f m z) :
    ∃ c : AddCircle L, PeakInputs i (densityLaw f) L c := by
  have hrw : 0 < trialFrequency*r := mul_pos trialFrequency_pos hr
  have hcos : 0 < 1-cos (trialFrequency*r) := by
    have h := strictAntiOn_cos (show 0 ∈ Icc (0:ℝ) π from ⟨le_rfl,pi_pos.le⟩)
      ⟨hrw.le,hrπ⟩ hrw
    simpa using sub_pos.mpr h
  let : IsProbabilityMeasure (densityLaw f) := density_probability hint hnn hi
  obtain ⟨c,hmax⟩ := circle_peak (by linarith : 0 < L) r (densityLaw f)
  have H := mean_window_seed_floor hf hint hnn hi hr hr1 hL hcos hloss hmax
  have hD : 0 ≤ ∫ z, (1-cos (trialFrequency*z))*excess f m z :=
    integral_nonneg_of_ae ((excess_nonneg hnn hfloor).mono fun z hz ↦ mul_nonneg (sub_nonneg.mpr (cos_le_one _)) hz)
  have hir : 0 ≤ i.radius := by
    have hh := hs.radius_eq.symm ▸ hr.le
    unfold decode unit at hh
    exact_mod_cast nonneg_of_mul_nonneg_left (show 0 ≤ (i.radius:ℝ)*(1/100000000000000) by linarith) (by norm_num : (0:ℝ)<1/100000000000000)
  refine ⟨c,⟨by simpa only [hs.radius_eq] using hmax,?_⟩⟩
  rw [hs.radius_eq]
  exact seed_round hs hden hD hδ hir hrπ H

theorem line_full_peak_inputs {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {m : ℝ} (hm : 4000000/9737931 ≤ m)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f t) :
    ∃ (j : Fin 50) (c : AddCircle shortPeriod), FourierCaps (densityLaw f) (lineEntry j).1 ∧
      PeakInputs (lineEntry j).1 (densityLaw f) shortPeriod c ∧
      ScalarBounds (lineEntry j).1 (4000000/9737931) (11/1000) 2 ∧
      amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (795527230409/125000000000000000) ∧
      (∫ z, (1-cos (trialFrequency*z))*excess f (4000000/9737931) z) ≤ decode (lineEntry j).1.deficit := by
  obtain ⟨j,hs,hangle,hδ⟩ := line_branch_inputs hint hnn hi hm hfloor
  have ht := hfloor.mono (fun _ h ↦ hm.trans h)
  have hrπ : trialFrequency*(11/1000) ≤ π := by unfold trialFrequency; linarith [pi_gt_d20]
  have hd := List.all_eq_true.mp line_den _ (List.getElem_mem (l:=lineBranches) (n:=j.val) (line_metadata.1.symm ▸ j.isLt))
  obtain ⟨c,H⟩ := peak_from_loss hf hint hnn hi hs (of_decide_eq_true hd) (by norm_num) (by norm_num)
    (by linarith [period_width] : 1+11/1000 ≤ shortPeriod) hrπ ht hδ
    ((excess_nonneg hnn ht).mono fun z hz ↦ mul_le_mul_of_nonneg_right
      (short_circle_loss trialFrequency_pos period_pos freq_period (by norm_num) hrπ z) hz)
  exact ⟨j,c,line_fourier_caps hf hint hnn hi ht j hangle,H,hs,hangle,hδ⟩

theorem diameter_full_peak_inputs {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    (hsupp : Function.support f ⊆ Icc (0:ℝ) (1001/1000)) {m : ℝ} (hm : 10000/24347 ≤ m)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f t) :
    ∃ (j : Fin 50) (c : AddCircle (2*shortPeriod)), FourierCaps (densityLaw f) (diameterEntry j).1 ∧
      PeakInputs (diameterEntry j).1 (densityLaw f) (2*shortPeriod) c ∧
      ScalarBounds (diameterEntry j).1 (10000/24347) (39/1000) 1 ∧
      amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (11949294500179/125000000000000000) ∧
      (∫ z, (1-cos (trialFrequency*z))*excess f (10000/24347) z) ≤ decode (diameterEntry j).1.deficit := by
  obtain ⟨j,hs,hangle,hδ⟩ := diameter_branch_inputs hint hnn hi hm hfloor
  have ht := hfloor.mono (fun _ h ↦ hm.trans h)
  have hrπ : trialFrequency*(39/1000) ≤ π := by unfold trialFrequency; linarith [pi_gt_d20]
  have hd := List.all_eq_true.mp diameter_den _ (List.getElem_mem (l:=diameterBranches) (n:=j.val) (diameter_metadata.1.symm ▸ j.isLt))
  obtain ⟨c,H⟩ := peak_from_loss hf hint hnn hi hs (of_decide_eq_true hd) (by norm_num) (by norm_num)
    (by linarith [period_width] : 1+39/1000 ≤ 2*shortPeriod) hrπ ht hδ (by
      filter_upwards [excess_nonneg hnn ht] with z hz
      by_cases h : |z| ≤ 1001/1000
      · have hsmall := short_circle_loss trialFrequency_pos period_pos freq_period (by norm_num) hrπ z
        rw [baseline_window_unfold (by norm_num) (by linarith [period_width]) h] at hsmall
        rw [baseline_window_unfold (by norm_num) (by linarith [period_width]) h]
        exact mul_le_mul_of_nonneg_right hsmall hz
      · rw [excess_outside (by norm_num) hsupp (lt_of_not_ge h),mul_zero,mul_zero])
  exact ⟨j,c,diameter_fourier_caps hf hint hnn hi ht j hangle,H,hs,hangle,hδ⟩

theorem line_peak_inputs {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {m : ℝ} (hm : 4000000/9737931 ≤ m)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f t) :
    ∃ (j : Fin 50) (c : AddCircle shortPeriod), FourierCaps (densityLaw f) (lineEntry j).1 ∧
      PeakInputs (lineEntry j).1 (densityLaw f) shortPeriod c := by
  obtain ⟨j,c,hf',hp,_⟩ := line_full_peak_inputs hf hint hnn hi hm hfloor
  exact ⟨j,c,hf',hp⟩

theorem diameter_peak_inputs {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    (hsupp : Function.support f ⊆ Icc (0:ℝ) (1001/1000)) {m : ℝ} (hm : 10000/24347 ≤ m)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f t) :
    ∃ (j : Fin 50) (c : AddCircle (2*shortPeriod)), FourierCaps (densityLaw f) (diameterEntry j).1 ∧
      PeakInputs (diameterEntry j).1 (densityLaw f) (2*shortPeriod) c := by
  obtain ⟨j,c,hf',hp,_⟩ := diameter_full_peak_inputs hf hint hnn hi hsupp hm hfloor
  exact ⟨j,c,hf',hp⟩

end DiffBases.Certificate
