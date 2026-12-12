module

public import FEI.Activation

/-! Integer arithmetic for the activation bound at a grid point. -/
@[expose] public section
noncomputable section
namespace FEI
open Real

def actCheck (w e : ℕ) : Bool :=
  if w = 0 then decide (1386294362 ≤ e)
  else
    let d := 500 + w
    let g := w * (1000 + w)
    let N := (420 * 500 * d^4 + 70 * 500^3 * d^2 + 28 * 500^5) * g + 15 * 500^7
    let D := 420 * d^5 * g
    decide (1000000000 * N ≤ e * D)

private theorem act_fraction {w : ℝ} (hw : 0 < w) :
    let d := 500 + w
    let g := w * (1000 + w)
    let z := 1 / (2 * (w / 1000) + 1)
    z + z^3/6 + z^5/15 + z^7/(28*(1-z^2)) =
      ((420 * 500 * d^4 + 70 * 500^3 * d^2 + 28 * 500^5) * g + 15 * 500^7) /
        (420 * d^5 * g) := by
  let d := 500 + w
  let g := w * (1000 + w)
  have hd : 0 < d := by unfold d; positivity
  have hg : 0 < g := by unfold g; positivity
  have hz : 1 / (2 * (w / 1000) + 1) = 500 / d := by
    unfold d
    field_simp
    ring
  have hz' : 1 - (500 / d)^2 = g / d^2 := by
    field_simp
    unfold d g
    ring
  dsimp only
  rw [hz,hz']
  change _ = ((420 * 500 * d^4 + 70 * 500^3 * d^2 + 28 * 500^5) * g + 15 * 500^7) /
    (420 * d^5 * g)
  field_simp
  ring

theorem actCheck_sound {w e : ℕ} (h : actCheck w e = true) :
    activation ((w:ℝ)/1000) ≤ (e:ℝ)/1000000000 := by
  by_cases hw : w = 0
  · subst w
    simp only [actCheck, ite_true, decide_eq_true_eq] at h
    have he : (1386294362 : ℝ) ≤ e := by exact_mod_cast h
    rw [Nat.cast_zero,zero_div,activation_zero,log_four]
    linarith only [he,log_two_lt_d9]
  have hw' : 0 < (w : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw
  refine (activation_le (by positivity : 0 < (w:ℝ)/1000)).trans ?_
  rw [act_fraction hw',div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [mul_comm _ (1000000000 : ℝ)]
  simp only [actCheck, ite_eq_right hw, decide_eq_true_eq] at h
  exact_mod_cast h

end FEI
