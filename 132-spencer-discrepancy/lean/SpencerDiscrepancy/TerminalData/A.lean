import SpencerDiscrepancy.TerminalData.A.Leaves00
import SpencerDiscrepancy.TerminalData.A.Leaves01
import SpencerDiscrepancy.TerminalData.A.Leaves02
import SpencerDiscrepancy.TerminalData.A.Leaves03
import SpencerDiscrepancy.TerminalData.A.Leaves04
import SpencerDiscrepancy.TerminalData.A.Leaves05
import SpencerDiscrepancy.TerminalData.A.Leaves06
import SpencerDiscrepancy.TerminalData.A.Leaves07
import SpencerDiscrepancy.TerminalData.A.Leaves08
import SpencerDiscrepancy.Wall

/-! Terminal price for every positive probability in branch A. -/

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem terminal {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  by_cases h : x ≤ (1/137438953472)
  · refine ⟨14,?_⟩
    change price profile clock offset residual (12431/10000) (33/20) x
    apply below_tiny validA (by norm_num [clock]) hx h
      (by norm_num [clock,profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop])
    · have hV : V profile = (31/10) := by norm_num [profile,Profile.A, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, Cells.A.params, Cells.A.Block000.start, Cells.A.Block069.stop]
      rw [hV,le_div_iff₀ (by norm_num)]
      apply le_trans _ rootLo
      norm_num
    · unfold price
      apply le_trans _ cost0
      have hl : Real.log 137438953472 ≤ (32058057101/1250000000) := (LogBounds.scaled (x := 137438953472) (m := 1) 37 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
      norm_num [offset,residual] at *
      linarith
  · have hh : ∀ x ∈ Set.Icc ((1/137438953472) : ℝ) 1, ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x :=
      (interval_union (interval_union (interval_union (interval_union (interval_union leaf0 (interval_union leaf1 leaf2)) (interval_union leaf3 (interval_union leaf4 leaf5))) (interval_union (interval_union leaf6 (interval_union leaf7 leaf8)) (interval_union leaf9 (interval_union leaf10 leaf11)))) (interval_union (interval_union (interval_union leaf12 (interval_union leaf13 leaf14)) (interval_union leaf15 (interval_union leaf16 leaf17))) (interval_union (interval_union leaf18 (interval_union leaf19 leaf20)) (interval_union leaf21 (interval_union leaf22 leaf23))))) (interval_union (interval_union (interval_union (interval_union leaf24 (interval_union leaf25 leaf26)) (interval_union leaf27 (interval_union leaf28 leaf29))) (interval_union (interval_union leaf30 (interval_union leaf31 leaf32)) (interval_union leaf33 (interval_union leaf34 leaf35)))) (interval_union (interval_union (interval_union leaf36 (interval_union leaf37 leaf38)) (interval_union leaf39 (interval_union leaf40 leaf41))) (interval_union (interval_union leaf42 (interval_union leaf43 leaf44)) (interval_union (interval_union leaf45 leaf46) (interval_union leaf47 leaf48))))))
    exact hh x ⟨le_of_not_ge h,hx'⟩

end SpencerDiscrepancy.TerminalData.A
