import AmbidextrousSofa.OtherRows

namespace AmbidextrousSofa.Radix
structure SourceOther where
  row : Nat
  middle : Fin 8
  exit : Fin 8
  grid : Grid
  rule : OtherRule

def SourceOther.check (t : SourceOther) : Bool :=
  let f := t.rule.form t.middle t.exit t.grid
  t.rule.good t.middle t.exit t.grid && f.inRange (layoutWidth t.middle t.exit t.grid) &&
    (IntegerChecks.rows.get t.row).agrees (f.row 100000 1000000000 true)

theorem SourceOther.realized {S s z} (t : SourceOther) (b : CaseBody S s t.middle t.exit z)
    (h : t.check=true) :
    (IntegerChecks.rows.get t.row).holds (fun i : Fin (columnCount b t.grid) => 100000*column b t.grid i.val) := by
  obtain ⟨⟨hg,hi⟩,he⟩ := by simpa only [SourceOther.check,Bool.and_eq_true] using h
  rw [Row.eq_of_agrees he]
  exact t.rule.holds b t.grid hg hi

end AmbidextrousSofa.Radix
