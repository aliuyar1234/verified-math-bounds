import AmbidextrousSofa.PointRows

namespace AmbidextrousSofa.Radix
open Slices

structure SourcePoint where
  row : Nat
  middle : Fin 8
  exit : Fin 8
  grid : Grid
  rule : PointRule

def SourcePoint.check (t : SourcePoint) : Bool :=
  t.rule.inBounds t.middle t.exit t.grid &&
    (IntegerChecks.rows.get t.row).agrees (t.rule.rounded t.middle t.exit t.grid)

theorem SourcePoint.realized {S s z} (t : SourcePoint) (b : CaseBody S s t.middle t.exit z)
    (h : t.check=true) :
    (IntegerChecks.rows.get t.row).holds (fun i : Fin (columnCount b t.grid) => 100000*column b t.grid i.val) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  rw [Row.eq_of_agrees hb]
  exact t.rule.holds b t.grid ha

end AmbidextrousSofa.Radix
