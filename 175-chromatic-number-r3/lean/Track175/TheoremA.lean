module

public import Track175.Reduction
public import Track175.Interval.Coverage
public import Track175.Interval.Middle
public import Track175.Interval.Tables

@[expose] public section

/-! Theorem A for measurable unit-distance avoidance in three-space. -/
namespace Track175
namespace Record
open Interval.Grid

theorem middle (t : ℝ) (ht : 0 ≤ t) (hu : t < 13600) : 0 ≤ witness t :=
  cover tables_valid.1 tables_valid.2 (fun _ hi => book_valid hi) t ht hu

theorem witness_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ witness t := by
  rcases lt_or_ge t 13600 with h|h
  · exact middle t ht h
  · exact outer h

theorem interior : Interior := fun t ht _ => witness_nonneg t ht.le

theorem theoremA : m₁ ≤ 1241 / 10000 ∧ (1241 : ℝ) / 10000 < 1 / 8 ∧ 9 ≤ χₘ :=
  theoremA_of_interior_and_cost interior cost

end Record

theorem density_bound : m₁ ≤ 1241 / 10000 := Record.theoremA.1

theorem coloring_bound : 9 ≤ χₘ := nine_of_density density_bound

theorem theoremA : m₁ ≤ 1241 / 10000 ∧ 9 ≤ χₘ := ⟨density_bound, coloring_bound⟩

end Track175
