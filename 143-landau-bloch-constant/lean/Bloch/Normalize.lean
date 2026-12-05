import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Set Metric Complex

namespace Bloch

/-- Disk automorphism taking zero to a. -/
noncomputable def shift (a z : ℂ) : ℂ := (a + z) / (1 + starRingEnd ℂ a * z)

private theorem automorphism_identity (a z : ℂ) :
    ‖1 + starRingEnd ℂ a * z‖ ^ 2 - ‖a + z‖ ^ 2 = (1-‖a‖^2)*(1-‖z‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

private theorem factor_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖^2 := by
  have hh := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

theorem den_ne {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 + starRingEnd ℂ a * z ≠ 0 := by
  have h := automorphism_identity a z
  have hpos := mul_pos (factor_pos ha) (factor_pos hz)
  intro e
  rw [e, norm_zero] at h
  nlinarith [sq_nonneg ‖a + z‖]

theorem shift_defect {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖shift a z‖^2 = (1-‖a‖^2)*(1-‖z‖^2) / ‖1 + starRingEnd ℂ a * z‖^2 := by
  have hpos := norm_pos_iff.mpr (den_ne ha hz)
  simp only [shift, norm_div, div_pow]
  let m := ‖1 + starRingEnd ℂ a * z‖ ^ 2
  have hm : m ≠ 0 := pow_ne_zero _ hpos.ne'
  change 1 - ‖a + z‖^2 / m = (1-‖a‖^2)*(1-‖z‖^2) / m
  rw [sub_div' hm, one_mul, ← automorphism_identity]

theorem shift_mem {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    shift a z ∈ ball (0 : ℂ) 1 := by
  have h := shift_defect ha hz
  have e := div_pos (mul_pos (factor_pos ha) (factor_pos hz))
    (sq_pos_of_pos (norm_pos_iff.mpr (den_ne ha hz)))
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (shift a z)]

theorem shift_deriv {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (shift a) (((1-‖a‖^2 : ℝ) : ℂ) / (1 + starRingEnd ℂ a * z)^2) z := by
  have hh := ((hasDerivAt_id z).const_add a).div
    (((hasDerivAt_id z).const_mul (starRingEnd ℂ a)).const_add 1) (den_ne ha hz)
  convert! hh using 1
  push_cast
  simp only [id_eq, mul_one, one_mul]
  have hs : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast at hs
  rw [← hs]
  ring

/-- Pick a true maximum on a compactly shrunken disk, including the boundary
in the optimization. Its positive value puts the maximizing point in the interior. -/
theorem exists_normalizing_point {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : deriv f 0 = 1)
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ a ∈ ball (0 : ℂ) 1, 1 ≤ (1-‖a‖^2) * ‖deriv f (s * a)‖ ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (1-‖z‖^2) * ‖deriv f (s * z)‖ ≤
        (1-‖a‖^2) * ‖deriv f (s * a)‖ := by
  have sm : MapsTo (fun z : ℂ => (s : ℂ) * z) (closedBall 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.mp hz)).trans_lt hs1
  let F (z : ℂ) := (1-‖z‖^2) * ‖deriv f (s * z)‖
  have hc : ContinuousOn F (closedBall 0 1) :=
    (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).mul
      (((hd.deriv isOpen_ball).continuousOn.comp (by fun_prop) sm).norm)
  have hz0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨a, ha, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨_, hz0⟩ hc
  have hbase : 1 ≤ F a := by simpa [F, h0] using hmax hz0
  have hi : a ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    contrapose! hbase
    have e := le_antisymm (mem_closedBall_zero_iff.mp ha) hbase
    simp [F, e]
  exact ⟨a, hi, hbase, fun _ hz => hmax hz⟩

end Bloch
