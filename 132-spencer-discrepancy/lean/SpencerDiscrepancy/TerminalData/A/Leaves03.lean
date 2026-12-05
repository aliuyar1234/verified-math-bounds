import SpencerDiscrepancy.TerminalData.A.Costs03
import SpencerDiscrepancy.TerminalData.A.Costs04

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem leaf18 : ∀ x ∈ Set.Icc ((1/67108864) : ℝ) (1/33554432), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (134217728/3) ≤ (35232723173/2000000000) := (LogBounds.scaled (x := (134217728/3)) (m := (4/3)) 25 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/67108864)) (b := (1/33554432)) (m := (3/134217728)) (H := (35232723173/2000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost18
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost19
    norm_num [line,offset,residual]

theorem leaf19 : ∀ x ∈ Set.Icc ((1/33554432) : ℝ) (1/16777216), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (67108864/3) ≤ (169232144059/10000000000) := (LogBounds.scaled (x := (67108864/3)) (m := (4/3)) 24 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/33554432)) (b := (1/16777216)) (m := (3/67108864)) (H := (169232144059/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost19
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost20
    norm_num [line,offset,residual]

theorem leaf20 : ∀ x ∈ Set.Icc ((1/16777216) : ℝ) (1/8388608), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (33554432/3) ≤ (81150336127/5000000000) := (LogBounds.scaled (x := (33554432/3)) (m := (4/3)) 23 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/16777216)) (b := (1/8388608)) (m := (3/33554432)) (H := (81150336127/5000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost20
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost21
    norm_num [line,offset,residual]

theorem leaf21 : ∀ x ∈ Set.Icc ((1/8388608) : ℝ) (1/4194304), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (16777216/3) ≤ (2427643757/156250000) := (LogBounds.scaled (x := (16777216/3)) (m := (4/3)) 22 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/8388608)) (b := (1/4194304)) (m := (3/16777216)) (H := (2427643757/156250000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost21
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost22
    norm_num [line,offset,residual]

theorem leaf22 : ∀ x ∈ Set.Icc ((1/4194304) : ℝ) (1/2097152), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (8388608/3) ≤ (148437728643/10000000000) := (LogBounds.scaled (x := (8388608/3)) (m := (4/3)) 21 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/4194304)) (b := (1/2097152)) (m := (3/8388608)) (H := (148437728643/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost22
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost23
    norm_num [line,offset,residual]

theorem leaf23 : ∀ x ∈ Set.Icc ((1/2097152) : ℝ) (1/1048576), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (4194304/3) ≤ (141506256837/10000000000) := (LogBounds.scaled (x := (4194304/3)) (m := (4/3)) 20 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/2097152)) (b := (1/1048576)) (m := (3/4194304)) (H := (141506256837/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost23
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost24
    norm_num [line,offset,residual]

end SpencerDiscrepancy.TerminalData.A
