import AmbidextrousSofa.CoreScalar
import AmbidextrousSofa.CoreHinge

namespace AmbidextrousSofa.Radix
open Set Ordered

inductive CoreRule where
  | ordinary (r : CoreStatic)
  | band (i : Nat) (p : QBox) (lower : Bool)
  | scalar (r : ScalarRule)
  | cell (i : Fin 24) (j : Fin 60) (p : QBox)
deriving Inhabited

def CoreRule.conditions : CoreRule → Conditions
  | .ordinary _ => []
  | .band i p _ => [(i,p)]
  | .scalar r => r.needs
  | .cell i _ p => [(i.val,p)]

def CoreRule.expression : CoreRule → Affine
  | .ordinary r => r.expr
  | .band i p lower => if lower then (Affine.cn p.l).sub (formAt i) else (formAt i).sub (.cn p.u)
  | .scalar r => r.expr
  | .cell i j p => coreCellExpr (keptIndex i) j p.l p.u

def CoreRule.well : CoreRule → Bool
  | .ordinary r => r.well
  | .cell _ _ p => decide (p.l<p.u)
  | _ => true

theorem CoreRule.valid {ps z} (w : CoreWitness ps z) (r : CoreRule)
    (ok : r.well=true) (box : r.conditions.hold (coreColumn ps z)) :
    r.expression.val (coreColumn ps z) ≤ 0 := by
  cases r with
  | ordinary q => exact q.valid w ok
  | cell i j p =>
    have h := box i.val p (by simp [conditions])
    rw [formAt_kept] at h
    exact coreCellExpr_valid w _ _ _ _ (of_decide_eq_true ok) h
  | scalar r => exact r.valid ps z box
  | band i p lower =>
    have h := box i p (by simp [conditions])
    cases lower
    · simpa only [expression,Bool.false_eq_true,ite_false,Affine.eval_sub,Affine.eval_cn,sub_nonpos] using h.2
    · simpa only [expression,ite_true,Affine.eval_sub,Affine.eval_cn,sub_nonpos] using h.1

structure CoreSource where
  row : Nat
  rule : CoreRule
deriving Inhabited

def CoreSource.check (s : CoreSource) :=
  s.rule.well && s.rule.expression.inRange 177 &&
    (IntegerChecks.rows.get s.row).agrees (s.rule.expression.row 1000000 100000000000 false)

theorem CoreSource.realized {ps z} (w : CoreWitness ps z) (s : CoreSource)
    (ok : s.check=true) (box : s.rule.conditions.hold (coreColumn ps z)) :
    (IntegerChecks.rows.get s.row).holds (fun i : Fin 177 => 1000000*coreColumn ps z i.val) := by
  obtain ⟨⟨hw,hg⟩,he⟩ := by simpa only [check,Bool.and_eq_true] using ok
  rw [Row.eq_of_agrees he]
  exact Affine.row_holds _ _ false _ _ w.nonnegative hg (s.rule.valid w hw box)

end AmbidextrousSofa.Radix
