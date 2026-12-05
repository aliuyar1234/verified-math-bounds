import SpencerDiscrepancy.TerminalData.A.Costs08

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem leaf48 : ∀ x ∈ Set.Icc ((3/4) : ℝ) 1, ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨6, ?_⟩
  change price profile clock offset residual (14043/50000) (13/20) x
  have hlog : Real.log (8/7) ≤ (1335313927/10000000000) := (LogBounds.scaled (x := (8/7)) (m := (8/7)) 0 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (3/4)) (b := 1) (m := (7/8)) (H := (1335313927/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost48
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost49
    norm_num [line,offset,residual]

end SpencerDiscrepancy.TerminalData.A
