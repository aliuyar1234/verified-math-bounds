import SpencerDiscrepancy.TerminalData.B.Leaves00
import SpencerDiscrepancy.TerminalData.B.Leaves01
import SpencerDiscrepancy.TerminalData.B.Leaves02
import SpencerDiscrepancy.Wall

/-! Terminal price for every positive probability in branch B. -/

namespace SpencerDiscrepancy.TerminalData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem terminal {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : ∃ i : Fin 17, price profile clock offset residual (MomentData.B.costs i) (MomentData.B.temperatures i) x := by
  by_cases h : x ≤ (1/256)
  · refine ⟨12,?_⟩
    change price profile clock offset residual (18057/20000) (29/20) x
    apply below_tiny validB (by norm_num [clock]) hx h
      (by norm_num [clock,profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])
    · have hV : V profile = (137/50) := by norm_num [profile,Profile.B, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]
      rw [hV,le_div_iff₀ (by norm_num)]
      apply le_trans _ rootLo
      norm_num
    · unfold price
      apply le_trans _ cost0
      have hl : Real.log 256 ≤ (11090354889/2000000000) := (LogBounds.scaled (x := 256) (m := 1) 8 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
      norm_num [offset,residual] at *
      linarith
  · have hh : ∀ x ∈ Set.Icc ((1/256) : ℝ) 1, ∃ i : Fin 17, price profile clock offset residual (MomentData.B.costs i) (MomentData.B.temperatures i) x :=
      (interval_union (interval_union (interval_union leaf0 (interval_union leaf1 leaf2)) (interval_union (interval_union leaf3 leaf4) (interval_union leaf5 leaf6))) (interval_union (interval_union (interval_union leaf7 leaf8) (interval_union leaf9 leaf10)) (interval_union (interval_union leaf11 leaf12) (interval_union leaf13 leaf14))))
    exact hh x ⟨le_of_not_ge h,hx'⟩

end SpencerDiscrepancy.TerminalData.B
