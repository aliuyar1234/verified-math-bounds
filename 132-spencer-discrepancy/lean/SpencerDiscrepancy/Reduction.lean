import SpencerDiscrepancy.SmallDimensions
import SpencerDiscrepancy.Envelope

/-! Reduction from the analytic phase estimates to the two target inequalities. -/

namespace SpencerDiscrepancy

open Envelope

def HasSigning {n : ℕ} (A : Fin n → Fin n → ℝ) (bound : ℝ) : Prop :=
  ∃ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) ∧ ∀ i, |∑ j, A i j * e j| ≤ bound

theorem HasSigning.mono {n : ℕ} {A : Fin n → Fin n → ℝ} {a b : ℝ}
    (h : HasSigning A a) (hab : a ≤ b) : HasSigning A b := by
  obtain ⟨e,he,h'⟩ := h
  exact ⟨e,he,fun i ↦ (h' i).trans hab⟩

theorem signing_of_phase_bounds (n : ℕ) (hn : 1 ≤ n) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, |A i j| ≤ 1)
    (hphase : 24 ≤ n →
      HasSigning A (phaseA (1/Real.sqrt n)*Real.sqrt n) ∧
      HasSigning A (phaseB (1/Real.sqrt n)*Real.sqrt n)) :
    HasSigning A ((2833770984/1000000000 : ℝ)*Real.sqrt n) ∧
    HasSigning A ((2833183/1000000 : ℝ)*Real.sqrt n + 213/1000) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr := Real.sqrt_pos.mpr hn'
  by_cases h : n ≤ 23
  · have hs : HasSigning A ((14/5 : ℝ)*Real.sqrt n) := small_dimensions n hn h A hA
    exact ⟨hs.mono (by linarith), hs.mono (by linarith)⟩
  have h24 : (24 : ℝ) ≤ n := by exact_mod_cast (show 24 ≤ n by omega)
  let x : ℝ := 1/Real.sqrt n
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x^2 = 1/n := by dsimp [x]; rw [div_pow, Real.sq_sqrt hn'.le, one_pow]
  have hvar : 0 ≤ variance x := by
    unfold variance
    rw [hx']
    have hh : (1:ℝ)/n ≤ 1/24 := one_div_le_one_div_of_le (by norm_num) h24
    exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  obtain ⟨ha,hb⟩ := hphase (by omega)
  have hallow := uniform_bound hx hvar
  constructor
  · rcases le_total (phaseA x) (phaseB x) with h | h
    · exact ha.mono (mul_le_mul_of_nonneg_right ((min_eq_left h) ▸ hallow) hr.le)
    · exact hb.mono (mul_le_mul_of_nonneg_right ((min_eq_right h) ▸ hallow) hr.le)
  · apply ha.mono
    have hh := mul_le_mul_of_nonneg_right (leading_bound hx hvar) hr.le
    have hxr : x*Real.sqrt n=1 := div_mul_cancel₀ _ hr.ne'
    linarith

end SpencerDiscrepancy
