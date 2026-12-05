import AmbidextrousSofa.HingeRows
import AmbidextrousSofa.OtherRows
import AmbidextrousSofa.ApertureState

namespace AmbidextrousSofa.Radix
open Slices

structure SourceHinge where
  row : Nat
  middle : Fin 8
  exit : Fin 8
  grid : Grid
  bracket : Bracket
  kind : HingeKind

def SourceHinge.check (t : SourceHinge) : Bool :=
  let f := t.bracket.rule t.kind t.middle t.exit t.grid
  let iok := match t.kind with
    | .cell i => decide (i<t.grid.cells)
    | _ => true
  decide (t.bracket.angle<(meshAngles t.grid t.middle t.exit).length) &&
    decide (t.bracket.lower<t.bracket.upper) && iok && f.inRange (layoutWidth t.middle t.exit t.grid) &&
    (IntegerChecks.rows.get t.row).agrees (f.row 100000 1000000000 true)

theorem SourceHinge.realized {S s z} (t : SourceHinge) (b : CaseBody S s t.middle t.exit z)
    (box : t.bracket.contains s z t.middle t.exit t.grid) (h : t.check=true) :
    (IntegerChecks.rows.get t.row).holds (fun i : Fin (columnCount b t.grid) => 100000*column b t.grid i.val) := by
  obtain ⟨⟨⟨⟨hj,hab⟩,hi⟩,hr⟩,hh⟩ := by simpa only [SourceHinge.check,Bool.and_eq_true,decide_eq_true_eq] using h
  rw [Row.eq_of_agrees hh]
  rw [width_eq b t.grid] at hr
  apply Affine.row_holds _ _ true _ _ (column_lower b t.grid) hr
  apply bracket_real b t.grid t.bracket t.kind hj hab box
  intro i he
  rw [he] at hi
  exact of_decide_eq_true hi

end AmbidextrousSofa.Radix
