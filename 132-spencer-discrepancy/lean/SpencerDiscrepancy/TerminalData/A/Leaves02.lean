import SpencerDiscrepancy.TerminalData.A.Costs02
import SpencerDiscrepancy.TerminalData.A.Costs03

namespace SpencerDiscrepancy.TerminalData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells

theorem leaf12 : ∀ x ∈ Set.Icc ((1/4294967296) : ℝ) (1/2147483648), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (8589934592/3) ≤ (217752446699/10000000000) := (LogBounds.scaled (x := (8589934592/3)) (m := (4/3)) 31 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/4294967296)) (b := (1/2147483648)) (m := (3/8589934592)) (H := (217752446699/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost12
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost13
    norm_num [line,offset,residual]

theorem leaf13 : ∀ x ∈ Set.Icc ((1/2147483648) : ℝ) (1/1073741824), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (4294967296/3) ≤ (210820974893/10000000000) := (LogBounds.scaled (x := (4294967296/3)) (m := (4/3)) 30 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/2147483648)) (b := (1/1073741824)) (m := (3/4294967296)) (H := (210820974893/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost13
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost14
    norm_num [line,offset,residual]

theorem leaf14 : ∀ x ∈ Set.Icc ((1/1073741824) : ℝ) (1/536870912), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (2147483648/3) ≤ (203889503087/10000000000) := (LogBounds.scaled (x := (2147483648/3)) (m := (4/3)) 29 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/1073741824)) (b := (1/536870912)) (m := (3/2147483648)) (H := (203889503087/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost14
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost15
    norm_num [line,offset,residual]

theorem leaf15 : ∀ x ∈ Set.Icc ((1/536870912) : ℝ) (1/268435456), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (1073741824/3) ≤ (98479015641/5000000000) := (LogBounds.scaled (x := (1073741824/3)) (m := (4/3)) 28 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/536870912)) (b := (1/268435456)) (m := (3/1073741824)) (H := (98479015641/5000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost15
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost16
    norm_num [line,offset,residual]

theorem leaf16 : ∀ x ∈ Set.Icc ((1/268435456) : ℝ) (1/134217728), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (536870912/3) ≤ (47506639869/2500000000) := (LogBounds.scaled (x := (536870912/3)) (m := (4/3)) 27 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/268435456)) (b := (1/134217728)) (m := (3/536870912)) (H := (47506639869/2500000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost16
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost17
    norm_num [line,offset,residual]

theorem leaf17 : ∀ x ∈ Set.Icc ((1/134217728) : ℝ) (1/67108864), ∃ i : Fin 17, price profile clock offset residual (MomentData.A.costs i) (MomentData.A.temperatures i) x := by
  intro x hx
  refine ⟨13, ?_⟩
  change price profile clock offset residual (45191/50000) (31/20) x
  have hlog : Real.log (268435456/3) ≤ (183095087671/10000000000) := (LogBounds.scaled (x := (268435456/3)) (m := (4/3)) 26 (by norm_num) (by norm_num)).2.trans (by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])
  apply interval validA (a := (1/134217728)) (b := (1/67108864)) (m := (3/268435456)) (H := (183095087671/10000000000))
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost17
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost18
    norm_num [line,offset,residual]

end SpencerDiscrepancy.TerminalData.A
