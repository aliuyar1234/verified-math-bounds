module

public import Track175.Data.All
public import Track175.Dual

@[expose] public section

/-! The terms of the scalar function from the final witness, after collecting
equal distances, eliminating the parity continuation and folding symmetric
entries. The scale of the whole expression is 10^12. -/
noncomputable section
namespace Track175.Record
open Real

def witness (t : ℝ) : ℝ :=
  48250630394 + 3136164011 * cos t + assembled.f t

theorem origin : witness 0 = (10 : ℝ)^12 + 10479265 := by
  have h := assembled.verified.origin
  rw [assembled_totals] at h
  rw [witness, h, cos_zero]
  norm_num

theorem tail (t : ℝ) (ht : 17179 ≤ t) : 0 ≤ witness t := by
  have h := assembled.verified.tail t ht
  rw [assembled_totals] at h
  norm_num at h
  unfold witness
  nlinarith only [h, sin_sq_add_cos_sq t, sq_nonneg (13819159880 * cos t + 3136164011)]

def Interior : Prop := ∀ t : ℝ, 0 < t → t < 17179 → 0 ≤ witness t

theorem majorant (h : Interior) : Majorant (10^12) witness := by
  refine ⟨by rw [origin]; norm_num, ?_⟩
  intro t ht
  rcases lt_or_ge t 17179 with hi | hi
  · exact h t ht hi
  · exact tail t hi

/-- The outstanding inequalities are separated from the proved endpoints,
periodization, mass normalization and coloring consequence. -/
theorem theoremA_of_interior_and_cost (hi : Interior)
    (hc : CostBound (10^12) (1241 / 10000) (1234 / 10000) witness) :
    m₁ ≤ 1241 / 10000 ∧ (1241 : ℝ) / 10000 < 1 / 8 ∧ 9 ≤ χₘ :=
  theoremA_of_spectral (majorant hi) hc

end Track175.Record
