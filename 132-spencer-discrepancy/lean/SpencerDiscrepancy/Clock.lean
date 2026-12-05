import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Piecewise affine residual clock, including the derivative from the left at every integer. -/

namespace SpencerDiscrepancy.Clock

open Finset

noncomputable section

def ramp (u : ℝ) : ℝ := min 1 (max 0 u)

def extra (s : ℝ) : ℝ := ∑ j ∈ range 20, ramp (s-(j+1 : ℝ))/(j+1)

def clock (s₁ s : ℝ) : ℝ := s-1 + extra s - extra s₁

theorem continuous_clock (s₁ : ℝ) : Continuous (clock s₁) := by
  unfold clock extra ramp
  fun_prop

theorem clock_start (s₁ : ℝ) : clock s₁ s₁ = s₁-1 := by unfold clock; ring

theorem clock_le {s₁ s : ℝ} (h : s ≤ s₁) : clock s₁ s ≤ s-1 := by
  have he : extra s ≤ extra s₁ := by
    unfold extra ramp
    gcongr
  unfold clock
  linarith

theorem clock_mono (s₁ : ℝ) : Monotone (clock s₁) := by
  intro u v huv
  unfold clock extra ramp
  gcongr

theorem clock_difference (s₁ s t : ℝ) (r : ℕ) (hr : r < 20)
    (ht : (r:ℝ)+1 ≤ t) (hts : t ≤ s) (hs : s ≤ (r:ℝ)+2) :
    clock s₁ t = clock s₁ s - ((r+2 : ℝ)/(r+1))*(s-t) := by
  have he : extra s - extra t = (s-t)/(r+1) := by
    unfold extra
    rw [← sum_sub_distrib]
    rw [sum_eq_single r]
    · have h1 : ramp (s - (r+1 : ℝ)) = s-(r+1 : ℝ) := by
        unfold ramp; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      have h2 : ramp (t - (r+1 : ℝ)) = t-(r+1 : ℝ) := by
        unfold ramp; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      rw [h1,h2]
      ring
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · have hj' : (j:ℝ)+1 ≤ r := by exact_mod_cast h
        simp [ramp, max_eq_right (show 0 ≤ s-(j+1 : ℝ) by linarith),
          max_eq_right (show 0 ≤ t-(j+1 : ℝ) by linarith),
          min_eq_left (show 1 ≤ s-(j+1 : ℝ) by linarith),
          min_eq_left (show 1 ≤ t-(j+1 : ℝ) by linarith)]
      · have hj' : (r:ℝ)+1 ≤ j := by exact_mod_cast h
        simp [ramp, max_eq_left (show s-(j+1 : ℝ) ≤ 0 by linarith),
          max_eq_left (show t-(j+1 : ℝ) ≤ 0 by linarith)]
    · simp [hr]
  have hr' : (0 : ℝ) < r+1 := by positivity
  have ht' := (eq_div_iff hr'.ne').mp he
  unfold clock
  field_simp
  linarith

theorem branchA : clock (18161/1000) (5855/1000) = 70083509/19144125 := by
  norm_num [clock, extra, ramp, sum_range_succ]

theorem branchB : clock (15216/1000) (5628/1000) = 160854389/45045000 := by
  norm_num [clock, extra, ramp, sum_range_succ]

end
end SpencerDiscrepancy.Clock
