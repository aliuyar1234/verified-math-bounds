module

public import Track175.Cost
public import Track175.OuterData

@[expose] public section

namespace Track175.Record

theorem theoremA_of_middle (h : ∀ t : ℝ, 49/500 < t → t < 13600 → 0 ≤ witness t) :
    m₁ ≤ 1241 / 10000 ∧ (1241 : ℝ) / 10000 < 1 / 8 ∧ 9 ≤ χₘ :=
  theoremA_of_interior_and_cost (interior_iff.mpr h) cost

end Track175.Record
