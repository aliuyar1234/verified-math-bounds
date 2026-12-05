import SpencerDiscrepancy.TerminalData.A.Costs07
import SpencerDiscrepancy.TerminalData.A.Costs08

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem leaf42 : ∀ x ∈ Set.Icc ((1/4) : ℝ) (3/8), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨8, ?_⟩
  change price profile clock offset residual (9639/20000) 1 x
  have hlog : Real.log (16/5) ≤ (11631508099/10000000000) := (LogBounds.scaled (x := (16/5)) (m := (8/5)) 1 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/4)) (b := (3/8)) (m := (5/16)) (H := (11631508099/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost42
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost43
    norm_num [line,offset,residual]

theorem leaf43 : ∀ x ∈ Set.Icc ((3/8) : ℝ) (1/2), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨8, ?_⟩
  change price profile clock offset residual (9639/20000) 1 x
  have hlog : Real.log (16/7) ≤ (2066696433/2500000000) := (LogBounds.scaled (x := (16/7)) (m := (8/7)) 1 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (3/8)) (b := (1/2)) (m := (7/16)) (H := (2066696433/2500000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost43
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost44
    norm_num [line,offset,residual]

theorem leaf44 : ∀ x ∈ Set.Icc ((1/2) : ℝ) (9/16), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨7, ?_⟩
  change price profile clock offset residual (36239/100000) (4/5) x
  have hlog : Real.log (32/17) ≤ (1581306397/2500000000) := (LogBounds.scaled (x := (32/17)) (m := (32/17)) 0 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/2)) (b := (9/16)) (m := (17/32)) (H := (1581306397/2500000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost44
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost45
    norm_num [line,offset,residual]

theorem leaf45 : ∀ x ∈ Set.Icc ((9/16) : ℝ) (5/8), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨7, ?_⟩
  change price profile clock offset residual (36239/100000) (4/5) x
  have hlog : Real.log (32/19) ≤ (5212969237/10000000000) := (LogBounds.scaled (x := (32/19)) (m := (32/19)) 0 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (9/16)) (b := (5/8)) (m := (19/32)) (H := (5212969237/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost45
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost46
    norm_num [line,offset,residual]

theorem leaf46 : ∀ x ∈ Set.Icc ((5/8) : ℝ) (11/16), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨7, ?_⟩
  change price profile clock offset residual (36239/100000) (4/5) x
  have hlog : Real.log (32/21) ≤ (4212134651/10000000000) := (LogBounds.scaled (x := (32/21)) (m := (32/21)) 0 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (5/8)) (b := (11/16)) (m := (21/32)) (H := (4212134651/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost46
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost47
    norm_num [line,offset,residual]

theorem leaf47 : ∀ x ∈ Set.Icc ((11/16) : ℝ) (3/4), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨6, ?_⟩
  change price profile clock offset residual (14043/50000) (13/20) x
  have hlog : Real.log (32/23) ≤ (3302416869/10000000000) := (LogBounds.scaled (x := (32/23)) (m := (32/23)) 0 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (11/16)) (b := (3/4)) (m := (23/32)) (H := (3302416869/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost47
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost48
    norm_num [line,offset,residual]

end SpencerDiscrepancy.TerminalData.A
