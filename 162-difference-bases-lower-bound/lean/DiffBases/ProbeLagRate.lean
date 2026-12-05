import DiffBases.LagConfiguration
import DiffBases.ShellRates

open MeasureTheory Set Real

namespace DiffBases.Certificate

def probeCoefficient (i : Inputs) (t low e outer : ℤ) := max (divUp unit (dist i t))
  (divUp (unit+divUp outer e) (dist i low))

private theorem fixed_mono : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
private theorem dunit : decode unit=1 := by norm_num [decode,unit]

theorem probe_coefficient_pos (i : Inputs) (t low e outer : ℤ) (hd : 0 < dist i t) :
    0 < decode (probeCoefficient i t low e outer) := by
  have H := divUp_sound unit (dist i t) hd
  rw [dunit] at H
  exact ((one_div_pos.mpr ((decoded_pos_iff _).mpr hd)).trans_le H).trans_le (fixed_mono (le_max_left _ _))

/-- The probe has just two residual regions. Before its low threshold no
outer window is visible. Beyond that point its entire spill is charged to
the lower cosine deficit at the threshold. -/
theorem probe_lag_charge {f : ℝ → ℝ} (hnn : ∀ x, 0 ≤ f x) {m L : ℝ} {n : ℕ} (conf : LagConfiguration f m L n)
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    (ν : Measure ℝ) {i : Inputs} (angle : decode i.angle=trialFrequency) {t low e outer : ℤ}
    (ht : 0 < t) (ht' : decode t ≤ 199/1000) (hl : 0 ≤ low) (hl' : decode low ≤ 398/1000)
    (he : 0 < e) (hd : 0 < dist i t) (hld : 0 < dist i low) (side : n=2 ∨ decode low ≤ 397/1000)
    {s ρ : ℝ} (hρ : 0 < ρ) (hrange : decode low ≤ s-ρ)
    (houter : ∀ z : ℝ, excess f m z ≠ 0 → decode low ≤ ‖(z:AddCircle L)‖ →
      (∫ y in (circleBall L 0 s)ᶜ, circleWindow L ρ (y:AddCircle L) z ∂ν) ≤ decode outer) :
    ∀ᵐ z ∂volume, (1-circleWindow L (decode t) 0 z +
      (∫ y in (circleBall L 0 s)ᶜ, circleWindow L ρ (y:AddCircle L) z ∂ν)/decode e)*excess f m z ≤
      decode (probeCoefficient i t low e outer)*((1-cos (trialFrequency*z))*excess f m z) := by
  have htpos := (decoded_pos_iff _).mpr ht
  have ha : 0 ≤ i.angle := (decoded_nonneg_iff _).mp (by rw [angle]; exact trialFrequency_pos.le)
  have hd' := (decoded_pos_iff _).mpr hd
  have hdt := dist_sound i ht.le ha (by rw [angle]; unfold trialFrequency; linarith [pi_gt_d20])
  rw [angle] at hdt
  have hdv := divUp_sound unit (dist i t) hd
  rw [dunit] at hdv
  filter_upwards [excess_nonneg hnn floor] with z hn
  by_cases h : excess f m z=0
  · simp [h]
  let d := 1-cos (trialFrequency*z)
  let loss := 1-circleWindow L (decode t) 0 z
  let spill := ∫ y in (circleBall L 0 s)ᶜ, circleWindow L ρ (y:AddCircle L) z ∂ν
  have d0 : 0 ≤ d := sub_nonneg.mpr (cos_le_one _)
  have h0 : 0 ≤ loss := sub_nonneg.mpr (max_le zero_le_one (sub_le_self _ (by positivity)))
  have h1 : loss ≤ 1 := sub_le_self _ (le_max_left _ _)
  have hs0 : 0 ≤ spill := integral_nonneg (fun _ ↦ le_max_left _ _)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  change loss+spill/decode e ≤ decode (probeCoefficient i t low e outer)*d
  by_cases hz : ‖(z:AddCircle L)‖ ≤ decode low
  · have H := conf.loss _ htpos ht' z h
    change (1-cos (trialFrequency*decode t))*loss ≤ d at H
    have H' := (mul_le_mul_of_nonneg_right hdt h0).trans H
    have hloss : loss ≤ (1/decode (dist i t))*d := by
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ hd').mpr (by linarith)
    rw [show spill=0 from early_spill_zero ν hρ (hz.trans hrange),zero_div,add_zero]
    exact hloss.trans (mul_le_mul_of_nonneg_right (hdv.trans (fixed_mono (le_max_left _ _))) d0)
  · have hz' := (le_of_not_ge hz)
    have hcost := conf.integer_cost angle hl hl' z hz' h (side.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
    have HH := tail_rate e outer (dist i low) he (houter z h hz') hs0 h0 h1 hld hcost
    exact HH.trans (mul_le_mul_of_nonneg_right (fixed_mono (le_max_right _ _)) d0)

end DiffBases.Certificate
