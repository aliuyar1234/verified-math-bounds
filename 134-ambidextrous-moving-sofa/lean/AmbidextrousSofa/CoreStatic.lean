import AmbidextrousSofa.CoreWitness
import AmbidextrousSofa.PhysicalSupports

namespace AmbidextrousSofa.Radix
open Set Ordered Slices

def sideVar (right : Bool) (i : Fin 44) := if right then cVar i else bVar i
def sideSlope (right : Bool) (i : Fin 44) := if right then nq i else tq i
def endVar (right : Bool) := if right then cVar (Fin.last 43) else bVar 0
def prefixVar (right : Bool) := Affine.var (if right then 126 else 125)

theorem sideVar_val (ps : List PoseSupport) (z : ℝ) (right : Bool) (i : Fin 44) :
    (sideVar right i).val (coreColumn ps z)=support (quarterGraph ps right) (sideSlope right i:ℝ) := by
  cases right <;> simp [sideVar,sideSlope,bVar,cVar,core_B,core_C,coreLeft,coreRight]

theorem sideSlope_positive (right : Bool) (i : Fin 44) : 0<(sideSlope right i:ℝ) := by
  cases right
  · simpa only [sideSlope,Bool.false_eq_true,ite_false,cast_tq] using core_ok.positiveLeft i
  · simpa only [sideSlope,ite_true,cast_nq] using core_ok.positiveRight i

theorem endVar_val (ps : List PoseSupport) (z : ℝ) (r : Bool) :
    (prefixVar r).val (coreColumn ps z)=prefixLoss (1/4) (coreSlope 0) ((endVar r).val (coreColumn ps z)) := by
  cases r
  · rw [show endVar false=bVar 0 from rfl,bVar,Affine.eval_var,core_B,prefixVar,Affine.eval_var];rfl
  · rw [show endVar true=cVar (Fin.last 43) from rfl,cVar,Affine.eval_var,core_C,prefixVar,Affine.eval_var];rfl

inductive CoreStatic where
  | cap (right : Bool) (i : Fin 44)
  | difference (kind : Fin 3) (right : Bool) (i j : Fin 44)
  | concave (right : Bool) (i j k : Fin 44)
  | prefixCost (right : Bool) (j : Fin 33)
  | delta
  | quarter (right : Bool) (i : Fin 44) (j : Fin 12)
  | ordinary (j : Nat)
  | plane (k : Fin 6)
deriving Inhabited

def CoreStatic.well : CoreStatic → Bool
  | .difference _ r i j => decide (sideSlope r i<sideSlope r j)
  | .concave r i j k => decide (sideSlope r i<sideSlope r j ∧ sideSlope r j<sideSlope r k)
  | _ => true

def CoreStatic.expr : CoreStatic → Affine
  | .cap r i => (sideVar r i).sub zVar
  | .difference kind r i j =>
    let t := sideSlope r i
    let u := sideSlope r j
    let d := (sideVar r j).sub (sideVar r i)
    if kind=0 then d.mult (-1) else if kind=1 then d.sub (.cn ((u-t)/4))
    else ((sideVar r j).mult (1/u)).sub ((sideVar r i).mult (1/t))
  | .concave r i j k =>
    let t := sideSlope r i
    let u := sideSlope r j
    let v := sideSlope r k
    (((sideVar r i).mult (v-u)).plus ((sideVar r j).mult (t-v))).plus ((sideVar r k).mult (u-t))
  | .prefixCost r j =>
    let t : ℚ := j.val/128
    (((endVar r).mult t).sub (prefixVar r)).sub (.cn (tq 0*t*t/2))
  | .delta => deltaExpr.mult (-1)
  | .quarter r i j =>
    let mid : ℚ := (2*j.val+1)/96
    ((sideVar r i).sub (.cn (sideSlope r i*mid))).sub (.var (quarterColumn r j.val))
  | .ordinary j =>
    let v : ℚ := j/100
    (lossExpr.plus (zVar.mult (2*(413/250)*v-1))).sub (.cn ((413/250)*v*v))
  | .plane k => exactCoreArea k

theorem CoreStatic.valid {ps z} (w : CoreWitness ps z) (rule : CoreStatic) (ok : rule.well=true) :
    rule.expr.val (coreColumn ps z)≤0 := by
  cases rule with
  | cap r i =>
    cases r
    · simpa [CoreStatic.expr,sideVar,bVar,zVar,core_B] using (w.supportRange i).1.2
    · simpa [CoreStatic.expr,sideVar,cVar,zVar,core_C] using (w.supportRange i).2.2
  | difference k r i j =>
    let g := quarterGraph ps r
    let t := (sideSlope r i:ℝ)
    let u := (sideSlope r j:ℝ)
    have h : t<u := by dsimp [t,u];exact_mod_cast of_decide_eq_true ok
    have hc := quarterGraph_compact ps r
    have hn := quarterGraph_nonempty ps r
    have ht := sideSlope_positive r i
    have hd := support_monotone hc hn (by rintro _ ⟨x,hx,rfl⟩;exact hx.1) h.le
    have hu := support_secant (q:=1/4) hc hn (by rintro _ ⟨x,hx,rfl⟩;exact hx.2) h.le
    have hr := support_ratio hc hn (by rintro _ ⟨x,_,rfl⟩;exact maximumLoss_nonneg ..) ht h.le
    unfold CoreStatic.expr
    dsimp only
    split_ifs <;> simp only [Affine.eval_sub,Affine.eval_cn,Affine.eval_mult,sideVar_val,Rat.cast_div,Rat.cast_one,Rat.cast_neg,
      Rat.cast_ofNat,Rat.cast_sub] <;> dsimp [t,u,g] at * <;> first | linarith only [hd,hu] | simpa [div_eq_inv_mul] using sub_nonpos.mpr hr
  | concave r i j k =>
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true ok
    have a : (sideSlope r i:ℝ)<sideSlope r j := by exact_mod_cast h₁
    have b : (sideSlope r j:ℝ)<sideSlope r k := by exact_mod_cast h₂
    have h := support_three (quarterGraph_compact ps r) (quarterGraph_nonempty ps r) a b
    simp only [CoreStatic.expr,Affine.eval_plus,Affine.eval_mult,sideVar_val,Rat.cast_sub]
    linarith only [h]
  | prefixCost r j =>
    let t : ℚ := j.val/128
    have h' : (t:ℝ)≤1/4 := by
      have hh : (j.val:ℝ)≤32 := by exact_mod_cast (show j.val≤32 by omega)
      dsimp [t];push_cast;linarith
    have h := prefix_tangent_le (v:=(endVar r).val (coreColumn ps z)) (core_ok.positiveLeft 0) h'
    simp only [CoreStatic.expr,Affine.eval_sub,Affine.eval_mult,Affine.eval_cn,endVar_val,Rat.cast_div,Rat.cast_mul,
      cast_tq,Rat.cast_ofNat,Rat.cast_natCast]
    dsimp [t] at h;push_cast at h
    linarith only [h]
  | delta =>
    simp only [CoreStatic.expr,deltaExpr,bVar,cVar,Affine.eval_sub,Affine.eval_mult,Affine.eval_var,
      Rat.cast_neg,Rat.cast_one,core_B,core_C]
    linarith only [w.delta]
  | quarter r i j =>
    simp only [CoreStatic.expr,Affine.eval_sub,Affine.eval_cn,Affine.eval_var,sideVar_val,core_quarter j.isLt,
      Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,sub_nonpos]
    exact quarter_lower ps r _ j.isLt
  | ordinary j =>
    have h := area_tangent (ht:=show (0:ℝ)≤413/250 by norm_num) (by linarith only [w.energy] :
      (413/250)*z^2+2*turnEnergy (ps.map (restrictedPose ps))≤z) ((j:ℝ)/100)
    simp only [CoreStatic.expr,Affine.eval_sub,Affine.eval_plus,Affine.eval_mult,Affine.eval_cn,zVar,Affine.eval_var,core_z,
      lossExpr_val,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_natCast]
    linarith only [h]
  | plane k => exact w.planes k

end AmbidextrousSofa.Radix
