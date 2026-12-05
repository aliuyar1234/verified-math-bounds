import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

open Complex Set Metric Filter Topology

namespace Bloch

/-- A Bloch-normalized derivative has a single holomorphic logarithm normalized
at zero. Its real part satisfies the growth bound on the entire disk. -/
theorem exists_normalized_log {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : deriv f 0 = 1)
    (hn : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, Complex.exp (g z) = deriv f z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (g z).re ≤ -Real.log (1 - ‖z‖ ^ 2) := by
  let D := ball (0 : ℂ) 1
  have hD : IsOpen D := isOpen_ball
  have hz0 : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
  let : ContractibleSpace D := Metric.contractibleSpace_ball zero_lt_one
  have hsc : IsSimplyConnected D := inferInstanceAs (SimplyConnectedSpace D)
  have hd' : DifferentiableOn ℂ (deriv f) D := hd.deriv hD
  have ha : (0 : ℂ) ∉ deriv f '' D := by
    rintro ⟨x, hx, e⟩
    exact hn x hx e
  obtain ⟨k, hk, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hD hd'.continuousOn ha
  have hk0 : Complex.exp (k 0) = 1 := (he hz0).trans h0
  have hkd : DifferentiableOn ℂ k D := by
    intro x hx
    have h := HasDerivAt.of_comp_left (hk.continuousAt (hD.mem_nhds hx))
      (Complex.hasDerivAt_exp _) (hd'.differentiableAt (hD.mem_nhds hx)).hasDerivAt
      (Complex.exp_ne_zero _) (he.eventuallyEq_of_mem (hD.mem_nhds hx))
    exact h.differentiableAt.differentiableWithinAt
  let g (z : ℂ) := k z - k 0
  have hg (z : ℂ) (hz : z ∈ D) : Complex.exp (g z) = deriv f z := by
    change Complex.exp (k z - k 0) = _
    rw [Complex.exp_sub, hk0, div_one]
    exact he hz
  refine ⟨g, hkd.sub_const _, sub_self _, hg, ?_⟩
  intro z hz
  have hnorm := mem_ball_zero_iff.mp hz
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h := hb z hz
  rw [← hg z hz, Complex.norm_exp] at h
  rw [← Real.exp_le_exp, Real.exp_neg, Real.exp_log hpos, ← one_div, le_div_iff₀ hpos]
  linarith

/-- The linear coefficient of the logarithm vanishes, by taking a real
directional derivative at the maximum enforced by the quadratic upper bound. -/
theorem log_deriv_zero {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (g z).re ≤ -Real.log (1 - ‖z‖ ^ 2)) :
    deriv g 0 = 0 := by
  have hg := (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
  have dir (v : ℂ) (hv : ‖v‖ = 1) : ((deriv g 0) * v).re = 0 := by
    let F (t : ℝ) := (g (v * (t : ℂ))).re + Real.log (1 - t ^ 2)
    have hcomp : HasDerivAt (fun z : ℂ => g (v * z)) (deriv g 0 * v) 0 := by
      simpa [Function.comp_def] using! (by simpa using hg : HasDerivAt g (deriv g 0) (v * 0)).comp 0
        ((hasDerivAt_id (0 : ℂ)).const_mul v)
    have hl : HasDerivAt (fun t : ℝ => Real.log (1 - t ^ 2)) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1).log (by norm_num)
    have hF : HasDerivAt F ((deriv g 0 * v).re) 0 := by
      simpa [F, Pi.add_def] using! hcomp.real_of_complex.add hl
    have hm : IsLocalMax F 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (ε := 1) zero_lt_one] with t ht
      have ht' : |t| < 1 := by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp ht
      have hh := hb (v * (t : ℂ)) (mem_ball_zero_iff.mpr (by simpa [norm_mul, hv] using ht'))
      have he : ‖v * (t : ℂ)‖ ^ 2 = t ^ 2 := by simp [hv]
      rw [he] at hh
      change F t ≤ F 0
      have hsum : (g (v * (t : ℂ))).re + Real.log (1 - t ^ 2) ≤ 0 := by linarith
      simpa [F, h0] using hsum
    exact hm.hasDerivAt_eq_zero hF
  apply Complex.ext
  · simpa using dir 1 (by simp)
  · simpa using dir Complex.I (by simp)

end Bloch
