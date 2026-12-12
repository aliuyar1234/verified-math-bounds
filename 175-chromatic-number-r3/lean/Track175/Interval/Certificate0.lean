module

public import Track175.Interval.Table0
public import Track175.Interval.SamplesWord

@[expose] public section

namespace Track175.Interval.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 8192

noncomputable def certified0 (j : ℕ) :=
  relation table0 0 j && rowOK table0 j && lower table0 Y j

private theorem check0from0 : (List.range' 0 8).all certified0 = true := by
  decide +kernel

private theorem check0from8 : (List.range' 8 8).all certified0 = true := by
  decide +kernel

private theorem check0from16 : (List.range' 16 8).all certified0 = true := by
  decide +kernel

private theorem check0from24 : (List.range' 24 8).all certified0 = true := by
  decide +kernel

private theorem check0from32 : (List.range' 32 8).all certified0 = true := by
  decide +kernel

private theorem check0from40 : (List.range' 40 8).all certified0 = true := by
  decide +kernel

private theorem check0from48 : (List.range' 48 8).all certified0 = true := by
  decide +kernel

private theorem check0from56 : (List.range' 56 8).all certified0 = true := by
  decide +kernel

private theorem check0from64 : (List.range' 64 8).all certified0 = true := by
  decide +kernel

private theorem check0from72 : (List.range' 72 8).all certified0 = true := by
  decide +kernel

private theorem check0from80 : (List.range' 80 8).all certified0 = true := by
  decide +kernel

private theorem check0from88 : (List.range' 88 8).all certified0 = true := by
  decide +kernel

theorem certificate0 : (List.range 96).all certified0 = true := by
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
  simp only [List.all_append,check0from0,
    check0from8,
    check0from16,
    check0from24,
    check0from32,
    check0from40,
    check0from48,
    check0from56,
    check0from64,
    check0from72,
    check0from80,
    check0from88,Bool.and_self]

end Track175.Interval.Grid
