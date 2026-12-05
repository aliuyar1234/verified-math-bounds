import DiffBases.ProbeDomainFacts
import DiffBases.ProbeLagRate
import DiffBases.ProbeCombination
import DiffBases.ProjectedLaws

open MeasureTheory Set Real

namespace DiffBases.Certificate

private theorem fixed_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring
private theorem dunit : decode unit=1 := by norm_num [decode,unit]
private theorem monotone_d : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
private theorem strict_d : StrictMono decode := by
  intro a b h; unfold decode unit; exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)
private theorem square_upper (a : ℤ) : (decode a)^2 ≤ decode (mulUp a a) := by simpa [sq] using mulUp_sound a a

def widePeak (i : Inputs) (ρ : ℤ) :=
  if mulUp (max i.curvature i.extraCurve) (mulUp ρ ρ)<unit then min i.upper i.extra else unit

theorem wide_peak_sound {μ : Measure ℝ} [IsProbabilityMeasure μ] {i : Inputs} {L : ℝ} {k : ℤ}
    (F : FourierCaps μ i) (period : trialFrequency*L=k*(2*π)) (hk : i.curvature=3509148623108410)
    (he : i.extraCurve=4136821135643092) {ρ : ℤ} (hρ : 0 < decode ρ) (z : ℝ) :
    potential μ L (decode ρ) z ≤ decode (widePeak i ρ) := by
  unfold widePeak
  split_ifs with h
  · have hK : 0 ≤ decode (max i.curvature i.extraCurve) := by rw [hk,he]; norm_num [decode,unit]
    have H := ((mul_le_mul_of_nonneg_left (square_upper ρ) hK).trans (mulUp_sound (max i.curvature i.extraCurve) (mulUp ρ ρ))).trans
      (monotone_d h.le)
    rw [dunit] at H
    have H1 := (mul_le_mul_of_nonneg_right (monotone_d (le_max_left i.curvature i.extraCurve)) (sq_nonneg (decode ρ))).trans H
    have H2 := (mul_le_mul_of_nonneg_right (monotone_d (le_max_right i.curvature i.extraCurve)) (sq_nonneg (decode ρ))).trans H
    rw [hk] at H1; rw [he] at H2
    rw [monotone_d.map_min]
    exact le_min (physical_peak_upper μ F period hρ H1 z) (normalized_extra_peak F period hρ H2 z)
  · rw [dunit]; exact potential_le_one μ

theorem outer_spill_le_potential (μ : Measure ℝ) [IsFiniteMeasure μ] (L ρ z : ℝ) (O : Set ℝ) :
    (∫ y in O, circleWindow L ρ (y:AddCircle L) z ∂μ) ≤ potential μ L ρ z := by
  have H : Integrable (circleWindow L ρ (z:AddCircle L)) μ := (integrable_const (1:ℝ)).mono'
    (translated_circleWindow_continuous _ _ _).aestronglyMeasurable (Filter.Eventually.of_forall (circleWindow_abs_le _ _ _))
  simp_rw [circleWindow_comm L ρ _ z]
  exact setIntegral_le_integral H (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _)

/-- Arithmetic and geometry behind the optional tightened bound for the
outer probe spill. The global bound always applies. -/
theorem probe_outer_bound {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x = 1) {m L R : ℝ} {n : ℕ} (conf : LagConfiguration f m L n)
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    {i : Inputs} (hs : ScalarBounds i m R n) (C : Candidate i (densityLaw f) L)
    (hm : 0 ≤ m) (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ decode i.deficit)
    {low ρ η e2 : ℤ} (hρ : 0 < decode ρ) (hη : 0 < decode η) (hηsmall : decode η < 398/1000)
    (hsize : (decode ρ)^2+C.seed.variance ≤ (decode η)^2)
    (hfactor : decode e2 ≤ C.seed.mass*(decode ρ)^2/(decode η)^2)
    (hdom : e2 ≤ 0 ∨ low ≤ η ∨ 0 < dist i (low-η))
    (hlow : decode low ≤ 398/1000) (hside : n=2 ∨ decode low ≤ 397/1000)
    (z : ℝ) (hz : decode low ≤ ‖(z:AddCircle L)‖) :
    let ν := (densityLaw f).map (centeredCoordinate L C.center)
    potential ν L (decode ρ) z ≤ decode (if η<low && 0<e2 then min (widePeak i ρ) (remoteRate i η e2 low) else widePeak i ρ) := by
  let μ := densityLaw f
  let ν := μ.map (centeredCoordinate L C.center)
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L C.center).aemeasurable).mpr inferInstance
  obtain ⟨k,hp⟩ := conf.frequency
  have glob := wide_peak_sound (centered_fourier_caps hp C.fourier C.center) hp hs.curvature_eq hs.extraCurve_eq hρ z
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hg,he⟩ := h
    have hd := (hdom.resolve_left (not_le_of_gt he)).resolve_left (not_le_of_gt hg)
    have hηL : decode η ≤ L/2 := by linarith [conf.period_pos]
    have hcost (x : ℝ) (hx : excess f m x ≠ 0) (hr : decode low-decode η ≤ ‖(x:AddCircle L)‖) :
        decode (dist i (low-η)) ≤ 1-cos (trialFrequency*x) := by
      apply conf.integer_cost hs.angle_eq (by omega) (by rw [fixed_sub]; linarith) x (by rwa [fixed_sub]) hx
      rcases hside with a | b
      · exact Or.inl a
      · exact Or.inr (Or.inl (by rw [fixed_sub]; linarith))
    have F := far_potential hf hint hnn hi C.seed hm hρ hη (by linarith) hηL hsize ((decoded_pos_iff _).mpr he) hfactor n conf.baseline
      ((decoded_pos_iff _).mpr hd) floor hδ hz (Filter.Eventually.of_forall hcost)
    have hh := remote_rate_sound i η e2 low (by rw [hs.periodFactor]; positivity) ((decoded_pos_iff _).mp hη).le he hs.floor_le hd
    rw [hs.periodFactor,Int.cast_natCast] at hh
    rw [monotone_d.map_min]; exact le_min glob (F.trans hh)
  · exact glob

end DiffBases.Certificate
