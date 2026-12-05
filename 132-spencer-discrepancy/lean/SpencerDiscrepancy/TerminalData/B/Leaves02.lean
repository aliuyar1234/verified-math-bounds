import SpencerDiscrepancy.TerminalData.B.Costs02

namespace SpencerDiscrepancy.TerminalData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem leaf12 : ∀ x ∈ Set.Icc ((5/8) : ℝ) (11/16), ∃ i : Fin 17, price profile clock offset residual (MomentData.B.costs i) (MomentData.B.temperatures i) x := by
  intro x hx
  refine ⟨7, ?_⟩
  change price profile clock offset residual (1078/3125) (4/5) x
  have hlog : Real.log (32/21) ≤ (4212134651/10000000000) := (LogBounds.scaled (x := (32/21)) (m := (32/21)) 0 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validB (a := (5/8)) (b := (11/16)) (m := (21/32)) (H := (4212134651/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost12
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost13
    norm_num [line,offset,residual]

theorem leaf13 : ∀ x ∈ Set.Icc ((11/16) : ℝ) (3/4), ∃ i : Fin 17, price profile clock offset residual (MomentData.B.costs i) (MomentData.B.temperatures i) x := by
  intro x hx
  refine ⟨6, ?_⟩
  change price profile clock offset residual (6639/25000) (13/20) x
  have hlog : Real.log (32/23) ≤ (3302416869/10000000000) := (LogBounds.scaled (x := (32/23)) (m := (32/23)) 0 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validB (a := (11/16)) (b := (3/4)) (m := (23/32)) (H := (3302416869/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost13
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost14
    norm_num [line,offset,residual]

theorem leaf14 : ∀ x ∈ Set.Icc ((3/4) : ℝ) 1, ∃ i : Fin 17, price profile clock offset residual (MomentData.B.costs i) (MomentData.B.temperatures i) x := by
  intro x hx
  refine ⟨6, ?_⟩
  change price profile clock offset residual (6639/25000) (13/20) x
  have hlog : Real.log (8/7) ≤ (1335313927/10000000000) := (LogBounds.scaled (x := (8/7)) (m := (8/7)) 0 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validB (a := (3/4)) (b := 1) (m := (7/8)) (H := (1335313927/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost14
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost15
    norm_num [line,offset,residual]

end SpencerDiscrepancy.TerminalData.B
