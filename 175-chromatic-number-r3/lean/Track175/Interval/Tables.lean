module

public import Track175.Interval.Certificate0
public import Track175.Interval.Certificate1
public import Track175.Interval.Homogeneous

@[expose] public section

namespace Track175.Interval.Grid

theorem tables_valid : Verified table0 0 Y ∧ Verified table1 1 Y := by
  have ha := certificate0
  have hb := certificate1
  simp only [List.all_eq_true,List.mem_range,certified0,certified1,Bool.and_eq_true] at ha hb
  exact ⟨⟨fun i hi => (ha i hi).1.1,fun j hj => (ha j hj).1.2,fun j hj => (ha j hj).2⟩,
    ⟨fun i hi => (hb i hi).1.1,fun j hj => (hb j hj).1.2,fun j hj => (hb j hj).2⟩⟩

end Track175.Interval.Grid
