import SpencerDiscrepancy.TerminalData.A.Costs00
import SpencerDiscrepancy.TerminalData.A.Costs01

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem leaf0 : ∀ x ∈ Set.Icc ((1/137438953472) : ℝ) (9/1099511627776), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨14, ?_⟩
  change price profile clock offset residual (12431/10000) (33/20) x
  have hlog : Real.log (2199023255552/17) ≤ (25585821059/1000000000) := (LogBounds.scaled (x := (2199023255552/17)) (m := (32/17)) 36 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/137438953472)) (b := (9/1099511627776)) (m := (17/2199023255552)) (H := (25585821059/1000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost0
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost1
    norm_num [line,offset,residual]

theorem leaf1 : ∀ x ∈ Set.Icc ((9/1099511627776) : ℝ) (5/549755813888), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨14, ?_⟩
  change price profile clock offset residual (12431/10000) (33/20) x
  have hlog : Real.log (2199023255552/19) ≤ (127372977119/5000000000) := (LogBounds.scaled (x := (2199023255552/19)) (m := (32/19)) 36 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (9/1099511627776)) (b := (5/549755813888)) (m := (19/2199023255552)) (H := (127372977119/5000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost1
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost2
    norm_num [line,offset,residual]

theorem leaf2 : ∀ x ∈ Set.Icc ((5/549755813888) : ℝ) (3/274877906944), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (1099511627776/11) ≤ (253279919497/10000000000) := (LogBounds.scaled (x := (1099511627776/11)) (m := (16/11)) 36 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (5/549755813888)) (b := (3/274877906944)) (m := (11/1099511627776)) (H := (253279919497/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost2
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost3
    norm_num [line,offset,residual]

theorem leaf3 : ∀ x ∈ Set.Icc ((3/274877906944) : ℝ) (1/68719476736), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (549755813888/7) ≤ (15679268683/625000000) := (LogBounds.scaled (x := (549755813888/7)) (m := (8/7)) 36 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (3/274877906944)) (b := (1/68719476736)) (m := (7/549755813888)) (H := (15679268683/625000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost3
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost4
    norm_num [line,offset,residual]

theorem leaf4 : ∀ x ∈ Set.Icc ((1/68719476736) : ℝ) (5/274877906944), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (549755813888/9) ≤ (124177577323/5000000000) := (LogBounds.scaled (x := (549755813888/9)) (m := (16/9)) 35 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/68719476736)) (b := (5/274877906944)) (m := (9/549755813888)) (H := (124177577323/5000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost4
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost5
    norm_num [line,offset,residual]

theorem leaf5 : ∀ x ∈ Set.Icc ((5/274877906944) : ℝ) (3/137438953472), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (549755813888/11) ≤ (246348447691/10000000000) := (LogBounds.scaled (x := (549755813888/11)) (m := (16/11)) 35 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (5/274877906944)) (b := (3/137438953472)) (m := (11/549755813888)) (H := (246348447691/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost5
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost6
    norm_num [line,offset,residual]

end SpencerDiscrepancy.TerminalData.A
