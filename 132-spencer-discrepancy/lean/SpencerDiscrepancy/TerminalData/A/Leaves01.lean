import SpencerDiscrepancy.TerminalData.A.Costs01
import SpencerDiscrepancy.TerminalData.A.Costs02

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem leaf6 : ∀ x ∈ Set.Icc ((3/137438953472) : ℝ) (1/34359738368), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (274877906944/7) ≤ (243936827123/10000000000) := (LogBounds.scaled (x := (274877906944/7)) (m := (8/7)) 35 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (3/137438953472)) (b := (1/34359738368)) (m := (7/274877906944)) (H := (243936827123/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost6
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost7
    norm_num [line,offset,residual]

theorem leaf7 : ∀ x ∈ Set.Icc ((1/34359738368) : ℝ) (3/68719476736), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (137438953472/5) ≤ (240370077683/10000000000) := (LogBounds.scaled (x := (137438953472/5)) (m := (8/5)) 34 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/34359738368)) (b := (3/68719476736)) (m := (5/137438953472)) (H := (240370077683/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost7
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost8
    norm_num [line,offset,residual]

theorem leaf8 : ∀ x ∈ Set.Icc ((3/68719476736) : ℝ) (1/17179869184), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (137438953472/7) ≤ (237005355317/10000000000) := (LogBounds.scaled (x := (137438953472/7)) (m := (8/7)) 34 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (3/68719476736)) (b := (1/17179869184)) (m := (7/137438953472)) (H := (237005355317/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost8
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost9
    norm_num [line,offset,residual]

theorem leaf9 : ∀ x ∈ Set.Icc ((1/17179869184) : ℝ) (3/34359738368), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (68719476736/5) ≤ (116719302939/5000000000) := (LogBounds.scaled (x := (68719476736/5)) (m := (8/5)) 33 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/17179869184)) (b := (3/34359738368)) (m := (5/68719476736)) (H := (116719302939/5000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost9
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost10
    norm_num [line,offset,residual]

theorem leaf10 : ∀ x ∈ Set.Icc ((3/34359738368) : ℝ) (1/8589934592), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (68719476736/7) ≤ (28759235439/1250000000) := (LogBounds.scaled (x := (68719476736/7)) (m := (8/7)) 33 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (3/34359738368)) (b := (1/8589934592)) (m := (7/68719476736)) (H := (28759235439/1250000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost10
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost11
    norm_num [line,offset,residual]

theorem leaf11 : ∀ x ∈ Set.Icc ((1/8589934592) : ℝ) (1/4294967296), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (17179869184/3) ≤ (28085489813/1250000000) := (LogBounds.scaled (x := (17179869184/3)) (m := (4/3)) 32 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/8589934592)) (b := (1/4294967296)) (m := (3/17179869184)) (H := (28085489813/1250000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost11
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost12
    norm_num [line,offset,residual]

end SpencerDiscrepancy.TerminalData.A
