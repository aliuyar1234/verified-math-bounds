module

public import Track175.Interval.Table1
public import Track175.Interval.SamplesWord

@[expose] public section

namespace Track175.Interval.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 8192

noncomputable def certified1 (j : ℕ) :=
  relation table1 1 j && rowOK table1 j && lower table1 Y j

private theorem check1from0 : (List.range' 0 8).all certified1 = true := by
  decide +kernel

private theorem check1from8 : (List.range' 8 8).all certified1 = true := by
  decide +kernel

private theorem check1from16 : (List.range' 16 8).all certified1 = true := by
  decide +kernel

private theorem check1from24 : (List.range' 24 8).all certified1 = true := by
  decide +kernel

private theorem check1from32 : (List.range' 32 8).all certified1 = true := by
  decide +kernel

private theorem check1from40 : (List.range' 40 8).all certified1 = true := by
  decide +kernel

private theorem check1from48 : (List.range' 48 8).all certified1 = true := by
  decide +kernel

private theorem check1from56 : (List.range' 56 8).all certified1 = true := by
  decide +kernel

private theorem check1from64 : (List.range' 64 8).all certified1 = true := by
  decide +kernel

private theorem check1from72 : (List.range' 72 8).all certified1 = true := by
  decide +kernel

private theorem check1from80 : (List.range' 80 8).all certified1 = true := by
  decide +kernel

private theorem check1from88 : (List.range' 88 8).all certified1 = true := by
  decide +kernel

theorem certificate1 : (List.range 96).all certified1 = true := by
  rw [show List.range 96 = (List.range' 0 8) ++
    (List.range' 8 8) ++
    (List.range' 16 8) ++
    (List.range' 24 8) ++
    (List.range' 32 8) ++
    (List.range' 40 8) ++
    (List.range' 48 8) ++
    (List.range' 56 8) ++
    (List.range' 64 8) ++
    (List.range' 72 8) ++
    (List.range' 80 8) ++
    (List.range' 88 8) by decide +kernel]
  simp only [List.all_append,check1from0,
    check1from8,
    check1from16,
    check1from24,
    check1from32,
    check1from40,
    check1from48,
    check1from56,
    check1from64,
    check1from72,
    check1from80,
    check1from88,Bool.and_self]

end Track175.Interval.Grid
