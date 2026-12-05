import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

open MeasureTheory

namespace Grothendieck

/-- This choice at zero makes the rule equivariant on the entire plane. -/
noncomputable def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem phase_norm_le (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases h : z = 0 <;> simp [phase, h]

theorem phase_norm_eq {z : ℂ} (h : z ≠ 0) : ‖phase z‖ = 1 := by simp [phase,h]

theorem phase_charge (a : Circle) (z : ℂ) : phase (a*z) = a*phase z := by
  simp [phase, mul_div_assoc]

noncomputable def shiftedPhase (h : ℝ → ℝ) (z w : ℂ) : ℂ :=
  phase (z + (h ‖w‖ : ℂ)*phase w)

theorem shiftedPhase_norm_le (h : ℝ → ℝ) (z w : ℂ) : ‖shiftedPhase h z w‖ ≤ 1 :=
  phase_norm_le _

theorem shiftedPhase_charge (h : ℝ → ℝ) (a : Circle) (z w : ℂ) :
    shiftedPhase h (a*z) (a*w) = a*shiftedPhase h z w := by
  unfold shiftedPhase
  rw [← phase_charge a, norm_mul, Circle.norm_coe, one_mul, phase_charge a w]
  congr 1
  ring

theorem shiftedPhase_measurable {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (fun p : ℂ × ℂ => shiftedPhase h p.1 p.2) := by
  unfold shiftedPhase phase
  fun_prop

end Grothendieck
