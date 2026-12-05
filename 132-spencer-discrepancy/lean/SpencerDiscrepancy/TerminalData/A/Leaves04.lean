import SpencerDiscrepancy.TerminalData.A.Costs04
import SpencerDiscrepancy.TerminalData.A.Costs05

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem leaf24 : ∀ x ∈ Set.Icc ((1/1048576) : ℝ) (1/524288), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (2097152/3) ≤ (134574785031/10000000000) := (LogBounds.scaled (x := (2097152/3)) (m := (4/3)) 19 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/1048576)) (b := (1/524288)) (m := (3/2097152)) (H := (134574785031/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost24
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost25
    norm_num [line,offset,residual]

theorem leaf25 : ∀ x ∈ Set.Icc ((1/524288) : ℝ) (1/262144), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (1048576/3) ≤ (63821656613/5000000000) := (LogBounds.scaled (x := (1048576/3)) (m := (4/3)) 18 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/524288)) (b := (1/262144)) (m := (3/1048576)) (H := (63821656613/5000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost25
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost26
    norm_num [line,offset,residual]

theorem leaf26 : ∀ x ∈ Set.Icc ((1/262144) : ℝ) (1/131072), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (524288/3) ≤ (6035592071/500000000) := (LogBounds.scaled (x := (524288/3)) (m := (4/3)) 17 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/262144)) (b := (1/131072)) (m := (3/524288)) (H := (6035592071/500000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost26
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost27
    norm_num [line,offset,residual]

theorem leaf27 : ∀ x ∈ Set.Icc ((1/131072) : ℝ) (1/65536), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (262144/3) ≤ (22756073923/2000000000) := (LogBounds.scaled (x := (262144/3)) (m := (4/3)) 16 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/131072)) (b := (1/65536)) (m := (3/262144)) (H := (22756073923/2000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost27
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost28
    norm_num [line,offset,residual]

theorem leaf28 : ∀ x ∈ Set.Icc ((1/65536) : ℝ) (1/32768), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (131072/3) ≤ (106848897809/10000000000) := (LogBounds.scaled (x := (131072/3)) (m := (4/3)) 15 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/65536)) (b := (1/32768)) (m := (3/131072)) (H := (106848897809/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost28
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost29
    norm_num [line,offset,residual]

theorem leaf29 : ∀ x ∈ Set.Icc ((1/32768) : ℝ) (1/16384), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (65536/3) ≤ (99917426003/10000000000) := (LogBounds.scaled (x := (65536/3)) (m := (4/3)) 14 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/32768)) (b := (1/16384)) (m := (3/65536)) (H := (99917426003/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost29
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost30
    norm_num [line,offset,residual]

end SpencerDiscrepancy.TerminalData.A
