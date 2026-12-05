import MinimumOverlap.ScalarData

namespace MinimumOverlap.Certificate.R2

/-- On the outer intervals each stored rational floor is at least the target. -/
theorem outer_floor {h : ℝ} (hl : (3:ℝ)/8000 ≤ h) (hu : h ≤ 1) :
    ∃ r ∈ outer, (r.lo : ℝ) ≤ h ∧ h ≤ r.hi ∧
      (380635951724713:ℝ)/10^15 ≤ r.bound := by
  obtain ⟨r,hr,h0,h1,ht⟩ := covered_sound outer_checks (by decide +kernel)
    (x := h) (by push_cast; exact hl) hu
  refine ⟨r,hr,h0,h1,?_⟩
  have he : constants.target = (380635951724713:ℚ)/10^15 := by decide +kernel
  have H := of_decide_eq_true ht
  change constants.target ≤ r.bound at H
  rw [he] at H
  have hcast : (((380635951724713:ℚ)/10^15 : ℚ) : ℝ) ≤ (r.bound : ℝ) := by exact_mod_cast H
  push_cast at hcast
  exact hcast

/-- For every real central lag, the certificate selects an interval on which the
final scalar expression is strictly positive. -/
theorem central_positive {x z G : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1)
    (hzlo : 2*x*constants.target ≤ z) (hzhi : z ≤ 2*x*constants.target+1/750)
    (hG0 : 0 ≤ G)
    (hG : (constants.varianceCap : ℝ) - 500*constants.bessel + 500*constants.bessel*z -
      z*z/750000 ≤ G) :
    ∃ r ∈ central, (r.lo : ℝ) ≤ x ∧ x ≤ r.hi ∧
      0 < (constants.base : ℝ) + constants.alpha*G/4 +
      constants.spin*(500-1/3-1000*x*constants.target) - constants.target*r.bound := by
  obtain ⟨r,hr,h0,h1,ht⟩ := covered_sound central_checks (by decide +kernel)
    (x := x) (by simpa only [Rat.cast_zero] using hl) hu
  exact ⟨r,hr,h0,h1,central_margin constants r (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ht x z G h0 h1 hzlo hzhi hG0 hG⟩

end MinimumOverlap.Certificate.R2
