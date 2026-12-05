import MinimumOverlap.Step

open MeasureTheory Set
namespace MinimumOverlap

theorem literal_shift_three (f : ℝ → ℝ) (h : Function.support f ⊆ Icc 0 2) :
    (∫ x, f x * (1-f (x+3))) = ∫ x, f x := by
  congr 1
  funext x
  by_cases hx : f x = 0
  · simp [hx]
  · have hx' := h hx
    have hs : f (x+3) = 0 := by
      by_contra he
      have hl := hx'.1
      have hr := (h he).2
      linarith
    simp [hs]

theorem literal_lower_bound (f : ℝ → ℝ) (h : Function.support f ⊆ Icc 0 2)
    (hm : (∫ x, f x) = 1) (M : ℝ) (hM : ∀ t, (∫ x, f x * (1-f (x+t))) ≤ M) :
    (380635951724713 : ℝ) / 10^15 ≤ M := by
  have ht := hM 3
  rw [literal_shift_three f h, hm] at ht
  exact le_trans (by norm_num) ht

end MinimumOverlap
