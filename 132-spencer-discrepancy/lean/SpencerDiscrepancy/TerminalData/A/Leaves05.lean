import SpencerDiscrepancy.TerminalData.A.Costs05
import SpencerDiscrepancy.TerminalData.A.Costs06

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem leaf30 : ∀ x ∈ Set.Icc ((1/16384) : ℝ) (1/8192), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (32768/3) ≤ (46492977099/5000000000) := (LogBounds.scaled (x := (32768/3)) (m := (4/3)) 13 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/16384)) (b := (1/8192)) (m := (3/32768)) (H := (46492977099/5000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost30
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost31
    norm_num [line,offset,residual]

theorem leaf31 : ∀ x ∈ Set.Icc ((1/8192) : ℝ) (1/4096), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (16384/3) ≤ (10756810299/1250000000) := (LogBounds.scaled (x := (16384/3)) (m := (4/3)) 12 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/8192)) (b := (1/4096)) (m := (3/16384)) (H := (10756810299/1250000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost31
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost32
    norm_num [line,offset,residual]

theorem leaf32 : ∀ x ∈ Set.Icc ((1/4096) : ℝ) (1/2048), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (8192/3) ≤ (79123010587/10000000000) := (LogBounds.scaled (x := (8192/3)) (m := (4/3)) 11 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/4096)) (b := (1/2048)) (m := (3/8192)) (H := (79123010587/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost32
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost33
    norm_num [line,offset,residual]

theorem leaf33 : ∀ x ∈ Set.Icc ((1/2048) : ℝ) (1/1024), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (4096/3) ≤ (72191538781/10000000000) := (LogBounds.scaled (x := (4096/3)) (m := (4/3)) 10 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/2048)) (b := (1/1024)) (m := (3/4096)) (H := (72191538781/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost33
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost34
    norm_num [line,offset,residual]

theorem leaf34 : ∀ x ∈ Set.Icc ((1/1024) : ℝ) (1/512), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (2048/3) ≤ (2610402679/400000000) := (LogBounds.scaled (x := (2048/3)) (m := (4/3)) 9 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/1024)) (b := (1/512)) (m := (3/2048)) (H := (2610402679/400000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost34
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost35
    norm_num [line,offset,residual]

theorem leaf35 : ∀ x ∈ Set.Icc ((1/512) : ℝ) (1/256), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (1024/3) ≤ (5832859517/1000000000) := (LogBounds.scaled (x := (1024/3)) (m := (4/3)) 8 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/512)) (b := (1/256)) (m := (3/1024)) (H := (5832859517/1000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost35
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost36
    norm_num [line,offset,residual]

end SpencerDiscrepancy.TerminalData.A
