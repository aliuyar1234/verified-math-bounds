import AmbidextrousSofa.CoreWitness
import AmbidextrousSofa.CoreAuxRows
import AmbidextrousSofa.CoreStatic

namespace AmbidextrousSofa.Radix
open Set Ordered

def formAt (i : Nat) := coreForms.getD i (.cn 0)
def keptIndex (i : Fin 24) : Fin 44 := retainedApex.getD i.val 0

theorem formAt_kept (i : Fin 24) : formAt i.val=coreApexExpr (keptIndex i) := by
  have hh : retainedApex.length=24 := by decide
  have hi : i.val<retainedApex.length := by rw [hh];exact i.isLt
  unfold formAt coreForms keptIndex
  rw [List.getD_eq_getElem _ _ (by simp [hh];omega),List.getElem_append_left (by simp [hh]),List.getElem_map,
    List.getD_eq_getElem _ _ hi]

theorem formAt_tail : formAt 24=hExpr ∧ formAt 25=deltaExpr ∧ formAt 26=zVar ∧ formAt 27=ellExpr ∧
    formAt 28=bVar 0 ∧ formAt 29=cVar (Fin.last 43) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

structure QBox where
  low : Int
  high : Int
deriving Inhabited, BEq

def QBox.l (p : QBox) : ℚ := p.low/1000000
def QBox.u (p : QBox) : ℚ := p.high/1000000
def QBox.has (p : QBox) (y : ℝ) := y ∈ Icc (p.l:ℝ) (p.u:ℝ)

abbrev Conditions := List (Nat × QBox)
def Conditions.hold (rs : Conditions) (x : Nat → ℝ) := ∀ j p,(j,p) ∈ rs → p.has ((formAt j).val x)

def excessExpr (t : ℚ) (p : QBox) (x : Affine) : Affine :=
  let v := (max 0 (p.l-t/4))^2
  let u := (max 0 (p.u-t/4))^2
  let s := if p.l<p.u then (u-v)/(p.u-p.l) else 0
  (.cn v : Affine).plus ((x.sub (.cn p.l)).mult s)

theorem excessExpr_val (t : ℚ) (p : QBox) (v : Affine) (x : Nat → ℝ) :
    (excessExpr t p v).val x=excessLine ((t:ℝ)/4) p.l p.u (v.val x) := by
  by_cases hh : p.l<p.u
  · have H := (Rat.cast_lt (K:=ℝ)).mpr hh
    simp [excessExpr,excessLine,excessSlope,hh,H]
  · have H : ¬(p.l:ℝ)<p.u := by exact_mod_cast hh
    simp [excessExpr,excessLine,excessSlope,hh,H]

inductive ScalarRule where
  | delta (p : QBox)
  | excess (b c : QBox) (v : ℚ)
  | square (h : QBox) (v : ℚ)
  | product (z e : QBox) (right : Bool)
deriving Inhabited

def ScalarRule.needs : ScalarRule → Conditions
  | .delta p => [(25,p)]
  | .excess b c _ => [(28,b),(29,c)]
  | .square h _ => [(24,h)]
  | .product z e _ => [(26,z),(27,e)]

def ScalarRule.expr : ScalarRule → Affine
  | .delta p =>
    let t := tq 0
    ((((prefixVar false).plus (prefixVar true)).sub (.var 176)).plus (.cn (1+p.l*p.u/(4*t)))).sub
      (deltaExpr.mult ((p.l+p.u)/(4*t)))
  | .excess b c v =>
    let t := tq 0
    let B := bVar 0
    let C := cVar (Fin.last 43)
    ((((Affine.cn 1).sub (.var 176)).plus ((B.plus C).mult (v/(2*t)))).sub (.cn (v*v/(4*t)))).sub
      (((excessExpr t b B).plus (excessExpr t c C)).mult (1/(2*t)))
  | .square h v =>
    ((((Affine.var 175).sub (hExpr.mult ((h.l+h.u)/coreKq))).plus (ellExpr.mult (2*v/coreKq)))).plus
      (.cn ((h.l*h.u-v*v)/coreKq))
  | .product p e right =>
    let a := if right then p.u else p.l
    let c := if right then e.l else e.u
    ((((Affine.var 175).sub (ellExpr.mult (2*a))).sub (zVar.mult (2*c+coreKq*(p.l+p.u))))).plus
      (.cn (2*a*c+coreKq*p.l*p.u))

theorem ScalarRule.valid (ps : List PoseSupport) (z : ℝ) (rule : ScalarRule)
    (ok : rule.needs.hold (coreColumn ps z)) : rule.expr.val (coreColumn ps z)≤0 := by
  let X := coreColumn ps z
  let B := coreLeft ps 0
  let C := coreRight ps (Fin.last 43)
  let t := coreSlope 0
  let K := 2*D coreSlope coreCot coreF coreG-413/250
  let ell := coreEll ps
  have hz : zVar.val X=z := by simp [zVar,X]
  have hB : (bVar 0).val X=B := by rw [bVar,Affine.eval_var];exact core_B ps z 0
  have hC : (cVar (Fin.last 43)).val X=C := by rw [cVar,Affine.eval_var];exact core_C ps z (Fin.last 43)
  have hD : deltaExpr.val X=B-C := by rw [deltaExpr,Affine.eval_sub,hB,hC]
  have hEll : ellExpr.val X=ell := ellExpr_val ps z
  have hK : (coreKq:ℝ)=K := cast_coreKq
  have hk : 0<K := core_constants.1
  have ht : 0<t := core_ok.positiveLeft 0
  have hV : (Affine.var 175).val X=V K z ell := by rw [Affine.eval_var];rfl
  have hJ : (Affine.var 176).val X=J t B C := by rw [Affine.eval_var];rfl
  have hH : hExpr.val X=ell+K*z := by rw [hExpr,Affine.eval_plus,Affine.eval_mult,hEll,hz,hK]
  have htq : (tq 0:ℝ)=t := cast_tq 0
  change rule.expr.val X≤0
  cases rule with
  | delta p =>
    have hd := ok 25 p (by simp [ScalarRule.needs])
    rw [formAt_tail.2.1,hD] at hd
    have H := J_secant_delta ht hd
    have pL : (prefixVar false).val X=prefixLoss (1/4) t B := by
      rw [endVar_val ps z false]
      change prefixLoss _ t ((bVar 0).val X)=_
      rw [hB]
    have pR : (prefixVar true).val X=prefixLoss (1/4) t C := by
      rw [endVar_val ps z true]
      change prefixLoss _ t ((cVar (Fin.last 43)).val X)=_
      rw [hC]
    simp only [ScalarRule.expr,Affine.eval_plus,Affine.eval_sub,Affine.eval_mult,Affine.eval_cn,Rat.cast_add,Rat.cast_one,
      Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,hJ,hD,htq,pL,pR]
    ring_nf at H ⊢
    linarith only [H]
  | excess b c v =>
    have hb := ok 28 b (by simp [ScalarRule.needs])
    have hc := ok 29 c (by simp [ScalarRule.needs])
    rw [formAt_tail.2.2.2.2.1,hB] at hb
    rw [formAt_tail.2.2.2.2.2,hC] at hc
    have H := J_excess_plane ht hb hc (v:ℝ)
    simp only [ScalarRule.expr,Affine.eval_sub,Affine.eval_plus,Affine.eval_cn,Affine.eval_mult,
      excessExpr_val,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,hB,hC,hJ,htq]
    ring_nf at H ⊢
    linarith only [H]
  | square h v =>
    have hh := ok 24 h (by simp [ScalarRule.needs])
    rw [formAt_tail.1,hH] at hh
    have H := V_secant_H hk hh (v:ℝ)
    simp only [ScalarRule.expr,Affine.eval_sub,Affine.eval_plus,Affine.eval_cn,Affine.eval_mult,Rat.cast_div,Rat.cast_mul,
      Rat.cast_sub,Rat.cast_add,Rat.cast_ofNat,hEll,hV,hH,hK]
    ring_nf at H ⊢
    linarith only [H]
  | product p e r =>
    have hp := ok 26 p (by simp [ScalarRule.needs])
    have he := ok 27 e (by simp [ScalarRule.needs])
    rw [formAt_tail.2.2.1,hz] at hp
    rw [formAt_tail.2.2.2.1,hEll] at he
    cases r
    · have H := V_secant_left hk.le hp he.2
      simp only [ScalarRule.expr,Bool.false_eq_true,ite_false,Affine.eval_plus,Affine.eval_sub,Affine.eval_mult,Affine.eval_cn,
        Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,hEll,hV,hK,hz]
      linarith only [H]
    · have H := V_secant_right hk.le hp he.1
      simp only [ScalarRule.expr,ite_true,Affine.eval_plus,Affine.eval_sub,Affine.eval_mult,Affine.eval_cn,
        Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,hEll,hV,hK,hz]
      linarith only [H]

end AmbidextrousSofa.Radix
