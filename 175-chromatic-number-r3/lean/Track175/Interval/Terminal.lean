module

public import Track175.Interval.Stability

@[expose] public section

noncomputable section
namespace Track175.Interval
open Bessel

theorem terminal_step (l : ℕ) {x : ℝ} (hx : 0 < x) (hu : x ≤ 135) :
    |j (180+l) x| * ((181+l).factorial : ℝ) ≤ 135^l * ((181).factorial : ℝ) := by
  induction l generalizing x with
  | zero =>
    simp only [add_zero,pow_zero,one_mul]
    exact mul_le_of_le_one_left (by positivity) (j_abs _ _)
  | succ l ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    obtain ⟨c,hc,he⟩ := j_step_mean (180+l) hx
    have hh := ih hc.1 (hc.2.le.trans hu)
    have hp := hc.1
    rw [he,abs_div,abs_of_pos (by positivity : 0 < ((180+l:ℕ):ℝ)+2),
      abs_mul,abs_of_pos hp,Nat.factorial_succ,Nat.cast_mul,
      show ((181+l+1:ℕ):ℝ) = ((180+l:ℕ):ℝ)+2 by push_cast; ring,
      ← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_assoc,pow_succ',mul_assoc]
    exact mul_le_mul (hc.2.le.trans hu) hh (by positivity) (by norm_num)

theorem terminal {x : ℝ} (hx : 0 < x) (hu : x < 135) : |j 255 x| ≤ tol := by
  have hh : |j 255 x| * ((256).factorial:ℝ) ≤ 135^75 * ((181).factorial:ℝ) :=
    terminal_step 75 hx hu.le
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (256).factorial by positivity)
  refine hh.trans ?_
  unfold tol
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by norm_num)]
  exact_mod_cast (show 135^75*(181).factorial*500000000000 ≤ (256).factorial by decide +kernel)

end Track175.Interval
