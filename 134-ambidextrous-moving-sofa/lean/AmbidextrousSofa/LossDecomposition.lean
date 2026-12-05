import AmbidextrousSofa.MirrorLoss
import AmbidextrousSofa.IntegralDomination
import AmbidextrousSofa.PhysicalPlane

namespace AmbidextrousSofa
open Set MeasureTheory intervalIntegral

noncomputable def centerProfile (ps : List PoseSupport) (x : ℝ) :=
  maximumLoss ps (fun p => p.innerLoss x)

theorem center_cont (ps : List PoseSupport) : Continuous (centerProfile ps) :=
  maximum_cont ps _ (fun p => by unfold PoseSupport.innerLoss;fun_prop)

theorem quarter_cont (ps : List PoseSupport) (side : Bool) : Continuous (quarterProfile ps side) :=
  maximum_cont ps _ (fun p => by fun_prop)

noncomputable def outsideIntegral (ps : List PoseSupport) (l r : ℝ) :=
  (∫ x in (1/4:ℝ)..l, centerProfile ps x)+(∫ x in r..(3/4:ℝ), centerProfile ps x)
noncomputable def outerIntegral (ps : List PoseSupport) :=
  (∫ x in (0:ℝ)..1/4, quarterProfile ps false x)+(∫ x in (0:ℝ)..1/4, quarterProfile ps true x)

theorem turn_decomposition (ps : List PoseSupport) :
    turnEnergy ps=outerIntegral ps+(∫ x in (1/4:ℝ)..3/4, centerProfile ps x) := by
  let L := quarterProfile ps false
  let R := fun x => quarterProfile ps true (1-x)
  let C := centerProfile ps
  have hcL := quarter_cont ps false
  have hcR : Continuous R := (quarter_cont ps true).comp (continuous_const.sub continuous_id)
  have hcC := center_cont ps
  have te (l r : ℝ) : IntervalIntegrable (turnLoss ps) volume l r := by
    have comp : IsCompact (uIcc l r) := isCompact_uIcc
    let μ := volume.restrict (uIcc l r)
    have hL : Integrable L μ := hcL.continuousOn.integrableOn_compact comp
    have hR : Integrable R μ := hcR.continuousOn.integrableOn_compact comp
    have hC : Integrable C μ := hcC.continuousOn.integrableOn_compact comp
    have he : turnLoss ps=(Iic (1/4:ℝ)).piecewise L ((Ici (3/4:ℝ)).piecewise R C) := by rfl
    rw [intervalIntegrable_iff',he]
    exact Integrable.piecewise measurableSet_Iic hL.integrableOn
      ((Integrable.piecewise measurableSet_Ici hR.integrableOn hC.integrableOn).integrableOn)
  rw [turnEnergy_interval,← integral_add_adjacent_intervals (b:=(1/4:ℝ)) (te ..) (te ..),
    ← integral_add_adjacent_intervals (a:=(1/4:ℝ)) (b:=(3/4:ℝ)) (te ..) (te ..)]
  have left : (∫ x in (0:ℝ)..1/4, turnLoss ps x)=∫ x in (0:ℝ)..1/4, L x := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    exact ite_eq_left hx.2.le
  have mid : (∫ x in (1/4:ℝ)..3/4, turnLoss ps x)=∫ x in (1/4:ℝ)..3/4, C x := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    rw [turnLoss,ite_eq_right hx.1.not_ge,ite_eq_right hx.2.not_ge]
    rfl
  have right : (∫ x in (3/4:ℝ)..1, turnLoss ps x)=∫ x in (3/4:ℝ)..1, R x := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    rw [turnLoss,ite_eq_right (by linarith [hx.1] : ¬x≤1/4),ite_eq_left hx.1.le]
    rfl
  have rev : (∫ x in (3/4:ℝ)..1, R x)=∫ x in (0:ℝ)..1/4, quarterProfile ps true x := by
    dsimp only [R]
    rw [integral_comp_sub_left,sub_self,show (1:ℝ)-3/4=1/4 by norm_num]
  rw [left,mid,right,rev]
  unfold outerIntegral
  change _+(_+_) = _+_+_
  dsimp only [L,C]
  ring

theorem turn_decomposition_at (ps : List PoseSupport) (l r : ℝ) :
    turnEnergy ps=outerIntegral ps+(∫ x in l..r, centerProfile ps x)+outsideIntegral ps l r := by
  rw [turn_decomposition,outsideIntegral]
  have hc := center_cont ps
  have ha := integral_add_adjacent_intervals (hc.intervalIntegrable (1/4) l (μ:=volume)) (hc.intervalIntegrable l r)
  have hb := integral_add_adjacent_intervals (hc.intervalIntegrable (1/4) r (μ:=volume)) (hc.intervalIntegrable r (3/4))
  linarith only [ha,hb]

end AmbidextrousSofa
