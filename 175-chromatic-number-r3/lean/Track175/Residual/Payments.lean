module

public import Track175.Residual.Entries

@[expose] public section

namespace Track175.Words
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem paid00 : passes 0 entries = true := by decide +kernel

theorem paid01 : passes 1 entries = true := by decide +kernel

theorem paid02 : passes 2 entries = true := by decide +kernel

theorem paid03 : passes 3 entries = true := by decide +kernel

theorem paid04 : passes 4 entries = true := by decide +kernel

theorem paid05 : passes 5 entries = true := by decide +kernel

theorem paid06 : passes 6 entries = true := by decide +kernel

theorem paid07 : passes 7 entries = true := by decide +kernel

theorem paid08 : passes 8 entries = true := by decide +kernel

theorem paid09 : passes 9 entries = true := by decide +kernel

theorem paid10 : passes 10 entries = true := by decide +kernel

theorem paid11 : passes 11 entries = true := by decide +kernel

theorem paid12 : passes 12 entries = true := by decide +kernel

theorem paid13 : passes 13 entries = true := by decide +kernel

theorem paid14 : passes 14 entries = true := by decide +kernel

theorem paid15 : passes 15 entries = true := by decide +kernel

theorem paid16 : passes 16 entries = true := by decide +kernel

theorem paid17 : passes 17 entries = true := by decide +kernel

theorem passes_all : ∀ i < 18, passes i entries := by
  have h : (List.range 18).all (fun i => passes i entries) = true := by
    rw [show List.range 18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] by decide]
    simp only [List.all_cons, List.all_nil, Bool.and_true, paid00, paid01, paid02, paid03, paid04, paid05, paid06, paid07, paid08, paid09, paid10, paid11, paid12, paid13, paid14, paid15, paid16, paid17]
  exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)

end Track175.Words
