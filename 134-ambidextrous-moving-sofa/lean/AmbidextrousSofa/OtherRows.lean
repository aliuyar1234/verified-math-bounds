import AmbidextrousSofa.CoupledColumns
import AmbidextrousSofa.StripColumns
import AmbidextrousSofa.AffineRows

namespace AmbidextrousSofa.Radix
open Set MeasureTheory Slices Schedule

def layoutWidth (m e : Fin 8) (g : Grid) : Nat := extraBase g m e+
  (if 0<m.val then 2 else 0)+(if 0<e.val then 2 else 0)

theorem width_eq {S s m e z} (b : CaseBody S s m e z) (grid : Grid) : layoutWidth m e grid=columnCount b grid := by
  by_cases hm : 0<m.val <;> by_cases he : 0<e.val <;>
    simp [layoutWidth,columnCount,extraBase,endColumns,hm,he]

def axisExpr (m e : Fin 8) (g : Grid) (j : Nat) (right : Bool) :=
  (Affine.var (supportIndex g j right)).mult (1/axisWeight (rosterAngle m e g j) right)
def rate (m e : Fin 8) (g : Grid) (j : Nat) (right : Bool) := axisRate (rosterAngle m e g j) right

theorem axisExpr_val {S s m e z} (b : CaseBody S s m e z) (g : Grid) (j : Nat) (right : Bool) :
    (axisExpr m e g j right).val (column b g)=axisColumn b g j right := by
  simp [axisExpr,axisColumn,div_eq_mul_inv,mul_comm]

inductive OtherRule where
  | adjacent (kind a b : Nat) (right : Bool)
  | concave (a b c : Nat) (right : Bool)
  | opposite (a b : Nat) (right : Bool)
  | strip (i : Nat) (exit upper : Bool)

def available (m e : Fin 8) (g : Grid) (j : Nat) : Bool := j<(meshAngles g m e).length
def frame (m e : Fin 8) (g : Grid) (j : Nat) : Bool := 48≤rosterAngle m e g j

def OtherRule.good (r : OtherRule) (m e : Fin 8) (g : Grid) : Bool :=
  let hv := available m e g
  let f := frame m e g
  match r with
  | .adjacent _ j k right => hv j && hv k && (f j == f k) && decide (rate m e g j right ≤ rate m e g k right)
  | .concave j k l right => hv j && hv k && hv l && (f j == f k) && (f k == f l) &&
      decide (rate m e g j right < rate m e g k right) && decide (rate m e g k right < rate m e g l right)
  | .opposite j k _ => hv j && hv k && !(f j) && f k
  | .strip i exit _ => decide (i<g.cells) && decide (0<(if exit then e.val else m.val))

def otherThickness (m e : Fin 8) (exit : Bool) : ℚ := 1/co (cut (if exit then e else m))
theorem cast_thickness (m e : Fin 8) (exit : Bool) : (otherThickness m e exit:ℝ)=stripThick m e exit := by
  cases exit <;> simp [otherThickness,stripThick,inverseCosAt]

def OtherRule.form (r : OtherRule) (m e : Fin 8) (g : Grid) : Affine :=
  let z := Affine.var 0
  match r with
  | .adjacent kind a b q =>
    let t := rate m e g a q
    let u := rate m e g b q
    let A := axisExpr m e g a q
    let B := axisExpr m e g b q
    if kind=0 then (B.mult (1/u)).sub (A.mult (1/t)) else
      if kind=1 then A.sub B else (B.sub A).sub (.cn (u-t))
  | .concave a b c q =>
    let t := rate m e g a q
    let u := rate m e g b q
    let v := rate m e g c q
    ((axisExpr m e g a q).mult (v-u)).plus (((axisExpr m e g c q).mult (u-t)).sub ((axisExpr m e g b q).mult (v-t)))
  | .opposite a b q => ((axisExpr m e g a q).plus (axisExpr m e g b q)).sub z
  | .strip i exit upper =>
    let B := Affine.var (stripBase g m e exit)
    let K := Affine.var (stripBase g m e exit+1)
    let M := (K.mult (cellMid g.cells i)).plus B
    if upper then ((z.mult (1-otherThickness m e exit)).sub M).sub (Affine.var (deficitIndex g i true))
    else M.sub (Affine.var (deficitIndex g i false))

theorem OtherRule.real {S s m e z} (b : CaseBody S s m e z) (g : Grid) (r : OtherRule)
    (h : r.good m e g=true) : (r.form m e g).val (column b g) ≤ 0 := by
  cases r with
  | adjacent which j k q =>
    simp only [good,Bool.and_eq_true,available,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨hj,hk⟩,hf⟩,ho⟩ := h
    obtain ⟨h₁,h₂,h₃⟩ := coupled_rows b g hj hk q hf ho
    unfold form
    dsimp only
    split_ifs with ha hb <;>
      simp only [Affine.eval_sub,Affine.eval_mult,Affine.eval_cn,axisExpr_val,Rat.cast_div,Rat.cast_one,Rat.cast_sub,rate]
    · rwa [one_div,one_div,mul_comm _ (axisColumn b g k q),mul_comm _ (axisColumn b g j q),
        ← div_eq_mul_inv,← div_eq_mul_inv,sub_nonpos]
    · exact sub_nonpos.mpr h₁
    · exact sub_nonpos.mpr h₂
  | concave j k l q =>
    simp only [good,Bool.and_eq_true,available,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hj,hk⟩,hl⟩,h₁⟩,h₂⟩,ha⟩,hb⟩ := h
    have hh := coupled_triple b g hj hk hl q h₁ h₂ ha hb
    dsimp only at hh
    simp only [form,Affine.eval_plus,Affine.eval_mult,Affine.eval_sub,axisExpr_val,Rat.cast_sub,rate]
    linarith only [hh]
  | opposite j k q =>
    simp only [good,Bool.and_eq_true,available,decide_eq_true_eq,frame,Bool.not_eq_true',decide_eq_false_iff_not,not_le] at h
    obtain ⟨⟨⟨hj,hk⟩,ha⟩,hb⟩ := h
    have hh := cross_columns b g hj hk q ha hb
    simp only [form,Affine.eval_sub,Affine.eval_plus,Affine.eval_var,column_zero,axisExpr_val,sub_nonpos]
    exact hh
  | strip i exit upper =>
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl,hr⟩ := strip_cell_columns b g exit h.2 h.1
    cases upper <;> simp only [form,Bool.false_eq_true,ite_false,ite_true,Affine.eval_sub,Affine.eval_plus,
      Affine.eval_mult,Affine.eval_var,column_zero,cast_mid,Rat.cast_sub,Rat.cast_one,cast_thickness]
    · linarith only [hl]
    · linarith only [hr]

theorem OtherRule.holds {S s m e z} (b : CaseBody S s m e z) (g : Grid) (r : OtherRule)
    (h : r.good m e g=true) (indices : (r.form m e g).inRange (layoutWidth m e g)=true) :
    ((r.form m e g).row 100000 1000000000 true).holds (fun i : Fin (columnCount b g) => 100000*column b g i.val) := by
  rw [width_eq b g] at indices
  exact Affine.row_holds _ _ true _ _ (column_lower b g) indices (r.real b g h)

end AmbidextrousSofa.Radix
