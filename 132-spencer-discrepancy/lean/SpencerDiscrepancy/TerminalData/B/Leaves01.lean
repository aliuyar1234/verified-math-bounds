import SpencerDiscrepancy.TerminalData.B.Costs01
import SpencerDiscrepancy.TerminalData.B.Costs02

namespace SpencerDiscrepancy.TerminalData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem leaf6 : ∀ x ∈ Set.Icc ((1/4) : ℝ) (3/8), ∃ i : Fin 17, price profile clock offset residual (MomentData.B.costs i) (MomentData.B.temperatures i) x := by
  intro x hx
  refine ⟨8, ?_⟩
  change price profile clock offset residual (11589/25000) 1 x
  have hlog : Real.log (16/5) ≤ (11631508099/10000000000) := (LogBounds.scaled (x := (16/5)) (m := (8/5)) 1 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validB (a := (1/4)) (b := (3/8)) (m := (5/16)) (H := (11631508099/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost6
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost7
    norm_num [line,offset,residual]

theorem leaf7 : ∀ x ∈ Set.Icc ((3/8) : ℝ) (7/16), ∃ i : Fin 17, price profile clock offset residual (MomentData.B.costs i) (MomentData.B.temperatures i) x := by
  intro x hx
  refine ⟨8, ?_⟩
  change price profile clock offset residual (11589/25000) 1 x
  have hlog : Real.log (32/13) ≤ (4503932727/5000000000) := (LogBounds.scaled (x := (32/13)) (m := (16/13)) 1 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validB (a := (3/8)) (b := (7/16)) (m := (13/32)) (H := (4503932727/5000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost7
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost8
    norm_num [line,offset,residual]

theorem leaf8 : ∀ x ∈ Set.Icc ((7/16) : ℝ) (15/32), ∃ i : Fin 17, price profile clock offset residual (MomentData.B.costs i) (MomentData.B.temperatures i) x := by
  intro x hx
  refine ⟨8, ?_⟩
  change price profile clock offset residual (11589/25000) 1 x
  have hlog : Real.log (64/29) ≤ (3957936267/5000000000) := (LogBounds.scaled (x := (64/29)) (m := (32/29)) 1 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validB (a := (7/16)) (b := (15/32)) (m := (29/64)) (H := (3957936267/5000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost8
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost9
    norm_num [line,offset,residual]

theorem leaf9 : ∀ x ∈ Set.Icc ((15/32) : ℝ) (1/2), ∃ i : Fin 17, price profile clock offset residual (MomentData.B.costs i) (MomentData.B.temperatures i) x := by
  intro x hx
  refine ⟨7, ?_⟩
  change price profile clock offset residual (1078/3125) (4/5) x
  have hlog : Real.log (64/31) ≤ (7248958789/10000000000) := (LogBounds.scaled (x := (64/31)) (m := (32/31)) 1 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validB (a := (15/32)) (b := (1/2)) (m := (31/64)) (H := (7248958789/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost9
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost10
    norm_num [line,offset,residual]

theorem leaf10 : ∀ x ∈ Set.Icc ((1/2) : ℝ) (9/16), ∃ i : Fin 17, price profile clock offset residual (MomentData.B.costs i) (MomentData.B.temperatures i) x := by
  intro x hx
  refine ⟨7, ?_⟩
  change price profile clock offset residual (1078/3125) (4/5) x
  have hlog : Real.log (32/17) ≤ (1581306397/2500000000) := (LogBounds.scaled (x := (32/17)) (m := (32/17)) 0 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validB (a := (1/2)) (b := (9/16)) (m := (17/32)) (H := (1581306397/2500000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost10
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost11
    norm_num [line,offset,residual]

theorem leaf11 : ∀ x ∈ Set.Icc ((9/16) : ℝ) (5/8), ∃ i : Fin 17, price profile clock offset residual (MomentData.B.costs i) (MomentData.B.temperatures i) x := by
  intro x hx
  refine ⟨7, ?_⟩
  change price profile clock offset residual (1078/3125) (4/5) x
  have hlog : Real.log (32/19) ≤ (5212969237/10000000000) := (LogBounds.scaled (x := (32/19)) (m := (32/19)) 0 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validB (a := (9/16)) (b := (5/8)) (m := (19/32)) (H := (5212969237/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost11
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost12
    norm_num [line,offset,residual]

end SpencerDiscrepancy.TerminalData.B
