import AmbidextrousSofa.ColumnRows
import AmbidextrousSofa.ActiveAreaRows

namespace AmbidextrousSofa.Radix
open Slices Set MeasureTheory Schedule

def rosterAngle (m e : Fin 8) (g : Grid) (j : Nat) := (meshAngles g m e).getD j 0
def cellMid (n i : Nat) : ℚ := ((i:ℚ)+1/2)/n

theorem cast_mid {n i : Nat} : ((cellMid n i:ℚ):ℝ)=(gridLeft n i+gridRight n i)/2 := by
  simp [cellMid,gridLeft,gridRight]
  ring

inductive PointRule where
  | slice (i : Nat)
  | cap (j : Nat) (right : Bool)
  | outer (j i : Nat) (right : Bool)
deriving Inhabited

def PointRule.inBounds (r : PointRule) (m e : Fin 8) (g : Grid) : Bool :=
  match r with
  | .slice i => i<g.cells
  | .cap j _ => j<(meshAngles g m e).length
  | .outer j i _ => decide (i<g.cells) && decide (j<(meshAngles g m e).length)

def PointRule.linear (r : PointRule) (m e : Fin 8) (g : Grid) : QTerms × ℚ :=
  match r with
  | .slice i => ([(0,-1),(deficitIndex g i false,1),(deficitIndex g i true,1)],0)
  | .cap j right =>
    let k := firstAngle (rosterAngle m e g j)
    ([(0,-(if right then si k else co k)),(supportIndex g j right,1)],0)
  | .outer j i right =>
    let a := rosterAngle m e g j
    let k := firstAngle a
    let c := co k
    let s := si k
    let y := deficitIndex g i (48≤a)
    let p := supportIndex g j right
    let v := cellMid g.cells i
    if right then ([(y,-1),(p,1/s)],c/s*(1-v))
    else ([(y,-1),(p,1/c)],s/c*v)

def PointRule.rounded (r : PointRule) (m e : Fin 8) (g : Grid) : Row :=
  let (ts,rhs) := r.linear m e g
  roundedRow 100000 1000000000 true ts rhs

noncomputable def columnCount {S s m e z} (b : CaseBody S s m e z) (g : Grid) :=
  1+2*g.cells+2*(meshAngles g m e).length+(endColumns b).length

theorem PointRule.holds {S s m e z} (b : CaseBody S s m e z) (g : Grid) (r : PointRule)
    (good : r.inBounds m e g=true) :
    (r.rounded m e g).holds (fun i : Fin (columnCount b g) => 100000*column b g i.val) := by
  have bi (i) (hi : i<g.cells) (side : Bool) : deficitIndex g i side<columnCount b g := by
    cases side <;> simp [deficitIndex,columnCount] <;> omega
  have si' (j) (hj : j<(meshAngles g m e).length) (right : Bool) : supportIndex g j right<columnCount b g := by
    cases right <;> simp [supportIndex,columnCount] <;> omega
  have zi : 0<columnCount b g := by unfold columnCount;omega
  apply roundedRow_holds 100000 1000000000 true _ _ (column b g) (column_lower b g)
  · intro t ht
    cases r with
    | slice i =>
      have hi : i<g.cells := of_decide_eq_true good
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact zi
      · exact bi i hi false
      · exact bi i hi true
    | cap j right =>
      have hj : j<(meshAngles g m e).length := of_decide_eq_true good
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
      rcases ht with rfl | rfl <;> first | exact zi | exact si' j hj _
    | outer j i right =>
      obtain ⟨hi,hj⟩ : i<g.cells ∧ j<(meshAngles g m e).length := by simpa [PointRule.inBounds] using good
      cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.mem_nil_iff,or_false] at ht <;>
        rcases ht with rfl | rfl <;> first | exact bi i hi _ | exact si' j hj _
  · cases r with
    | slice i =>
      have hh := column_deficit_sum b g (of_decide_eq_true good)
      simpa [qEval] using hh
    | cap j right =>
      have hj : j<(meshAngles g m e).length := of_decide_eq_true good
      let a := rosterAngle m e g j
      let k := firstAngle a
      let f := framed_body (finitePoseBody b.toFinitePoses) (48≤a)
      have hc : 0<(co k:ℝ) := by exact_mod_cast (table k).1
      have hs : 0<(si k:ℝ) := by exact_mod_cast (table k).2.2.1
      have hh := f.wall_bounds hc hs
      cases right <;> simp only [qEval,Bool.false_eq_true,ite_false,ite_true,Rat.cast_neg,
        Rat.cast_one,one_mul,Rat.cast_zero,add_zero,column_zero,column_support b g hj]
      · change -(co k:ℝ)*z+leftWall (framed s z (48≤a)) (co k) (si k) ≤ 0
        linarith only [hh.1.2]
      · change -(si k:ℝ)*z+rightWall (framed s z (48≤a)) (co k) (si k) ≤ 0
        linarith only [hh.2.2]
    | outer j i right =>
      obtain ⟨hi,hj⟩ : i<g.cells ∧ j<(meshAngles g m e).length := by simpa [PointRule.inBounds] using good
      have hh := column_outer b g hi hj
      cases right <;> simp only [qEval,Bool.false_eq_true,ite_false,ite_true,Rat.cast_neg,
        Rat.cast_one,add_zero,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,cast_mid,rosterAngle]
      · dsimp only at hh
        simpa [div_eq_mul_inv,sub_eq_add_neg,mul_comm,add_comm] using hh.1
      · dsimp only at hh
        simpa [div_eq_mul_inv,sub_eq_add_neg,mul_comm,add_comm] using hh.2

end AmbidextrousSofa.Radix
