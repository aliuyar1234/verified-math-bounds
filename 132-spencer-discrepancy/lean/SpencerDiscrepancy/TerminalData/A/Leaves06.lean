import SpencerDiscrepancy.TerminalData.A.Costs06
import SpencerDiscrepancy.TerminalData.A.Costs07

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem leaf36 : ∀ x ∈ Set.Icc ((1/256) : ℝ) (1/128), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (512/3) ≤ (12849280841/2500000000) := (LogBounds.scaled (x := (512/3)) (m := (4/3)) 7 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/256)) (b := (1/128)) (m := (3/512)) (H := (12849280841/2500000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost36
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost37
    norm_num [line,offset,residual]

theorem leaf37 : ∀ x ∈ Set.Icc ((1/128) : ℝ) (1/64), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (256/3) ≤ (44465651559/10000000000) := (LogBounds.scaled (x := (256/3)) (m := (4/3)) 6 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/128)) (b := (1/64)) (m := (3/256)) (H := (44465651559/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost37
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost38
    norm_num [line,offset,residual]

theorem leaf38 : ∀ x ∈ Set.Icc ((1/64) : ℝ) (1/32), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (128/3) ≤ (37534179753/10000000000) := (LogBounds.scaled (x := (128/3)) (m := (4/3)) 5 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/64)) (b := (1/32)) (m := (3/128)) (H := (37534179753/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost38
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost39
    norm_num [line,offset,residual]

theorem leaf39 : ∀ x ∈ Set.Icc ((1/32) : ℝ) (1/16), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨12, ?_⟩
  change price profile clock offset residual (10137/12500) (29/20) x
  have hlog : Real.log (64/3) ≤ (30602707947/10000000000) := (LogBounds.scaled (x := (64/3)) (m := (4/3)) 4 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/32)) (b := (1/16)) (m := (3/64)) (H := (30602707947/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost39
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost40
    norm_num [line,offset,residual]

theorem leaf40 : ∀ x ∈ Set.Icc ((1/16) : ℝ) (1/8), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨11, ?_⟩
  change price profile clock offset residual (2913/4000) (27/20) x
  have hlog : Real.log (32/3) ≤ (11835618071/5000000000) := (LogBounds.scaled (x := (32/3)) (m := (4/3)) 3 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/16)) (b := (1/8)) (m := (3/32)) (H := (11835618071/5000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost40
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost41
    norm_num [line,offset,residual]

theorem leaf41 : ∀ x ∈ Set.Icc ((1/8) : ℝ) (1/4), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨10, ?_⟩
  change price profile clock offset residual (65203/100000) (5/4) x
  have hlog : Real.log (16/3) ≤ (1046235271/625000000) := (LogBounds.scaled (x := (16/3)) (m := (4/3)) 2 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/8)) (b := (1/4)) (m := (3/16)) (H := (1046235271/625000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost41
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost42
    norm_num [line,offset,residual]

end SpencerDiscrepancy.TerminalData.A
