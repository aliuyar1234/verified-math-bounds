import AmbidextrousSofa.ColumnBounds
import AmbidextrousSofa.HingeRows
import AmbidextrousSofa.ApertureState
import AmbidextrousSofa.CoverageMask
import AmbidextrousSofa.Registry

namespace AmbidextrousSofa.Radix
open Set MeasureTheory Slices Schedule IntegerChecks

def signedTerms (m e : Fin 8) (g : Grid) (j : Nat) (sign : Int) : QTerms :=
  let k := firstAngle (rosterAngle m e g j)
  let c := co k
  let t := si k
  [(0,sign*(t-c)),(supportIndex g j false,sign*t),(supportIndex g j true,-(sign*c))]

def signedObjective (ts : QTerms) : Row :=
  sparseRow (100000*100000000*errorTerms 1000000000 (negateQ ts))
    (scaleTerms (-100000000) (roundedTerms 1000000000 (negateQ ts)))

theorem signedTerms_eval {S s m e z} (b : CaseBody S s m e z) (g : Grid) {j : Nat}
    (angle : j<(meshAngles g m e).length) (sg : Int) :
    let a := rosterAngle m e g j
    let k := firstAngle a
    (sg:ℝ)*(apertureValues s z a-100000*(co k:ℝ)^2)=
      100000*qEval (column b g) (signedTerms m e g j sg) := by
  simp only [signedTerms,qEval,Rat.cast_mul,Rat.cast_sub,Rat.cast_neg,Rat.cast_intCast,add_zero,column_zero,
    column_support b g angle,apertureValues,aperture,rosterAngle]
  ring

def objLimit (m e : Fin 8) (g : Grid) (r : Record) : ℚ :=
  let c := co (firstAngle (rosterAngle m e g r.form))
  1000000000*100000000*(r.sign*(r.endpoint:ℚ)-r.sign*100000*c^2)

def signedCheck (m e : Fin 8) (g : Grid) (r : Record) :=
  let ts := signedTerms m e g r.form r.sign
  decide (r.form<(meshAngles g m e).length) &&
    (r.objective.agrees (signedObjective ts)) && decide ((r.limit:ℚ)≤objLimit m e g r) &&
    (scaleTerms (-100000000) (roundedTerms 1000000000 (negateQ ts))).all (fun t => t.1<layoutWidth m e g)
def endCheck (r : Record) := r.objective.agrees ⟨0,0,0⟩ && decide (r.limit≤ -1)

private theorem checked_dim {S s m e z} (b : CaseBody S s m e z) (g : Grid) (r : Record)
    (box : r.bounds=fixedBox m e g) : r.bounds.length=columnCount b g := by
  rw [box,fixedBox,List.length_map,realBox_length,width_eq b g]

private theorem box_of_eq {S s m e z} (b : CaseBody S s m e z) (g : Grid)
    (xs : List (Int × Int)) (h : xs=fixedBox m e g) :
    ∀ i : Fin xs.length,(xs.get i).1 ≤ (100000:ℝ)*column b g i.val ∧
      (100000:ℝ)*column b g i.val ≤ (xs.get i).2 := by
  subst xs
  exact checked_column_box b g

private theorem selected_of_eq {a d n blob : Nat} (h : a=d) (x : Nat → ℝ)
    (hr : selectedRows rows (Row.holds (fun i : Fin d => x i.val)) n blob) :
    selectedRows rows (Row.holds (fun i : Fin a => x i.val)) n blob := by
  subst a
  exact hr

theorem signed_from_rows {S s m e z} (b : CaseBody S s m e z) (g : Grid) (r : Checked rows)
    (box : r.data.bounds=fixedBox m e g)
    (selected : selectedRows rows (Row.holds (fun i : Fin (columnCount b g) => 100000*column b g i.val))
      r.data.count r.data.blob) (ok : signedCheck m e g r.data=true) :
    (r.data.sign:ℝ)*(apertureValues s z (rosterAngle m e g r.data.form)-r.data.endpoint) ≤ 0 := by
  apply r.bound
  have hn := checked_dim b g r.data box
  obtain ⟨⟨⟨hj,hobj⟩,hlimit⟩,hix⟩ := by simpa only [signedCheck,Bool.and_eq_true,decide_eq_true_eq] using ok
  let ts := signedTerms m e g r.data.form r.data.sign
  let c := co (firstAngle (rosterAngle m e g r.data.form))
  have hl := (Rat.cast_le (K:=ℝ)).mpr hlimit
  simp only [objLimit,Rat.cast_mul,Rat.cast_intCast,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat] at hl
  apply signed_row_instance (n:=columnCount b g) 100000 1000000000 100000000 (by decide) (by decide) ts (column b g)
    (column_lower b g) rows r.data hn _ _ ((c:ℝ)^2) _ (signedTerms_eval b g hj _) hl _ (Row.eq_of_agrees hobj)
  · exact box_of_eq b g _ box
  · exact selected_of_eq hn (fun i => 100000*column b g i) selected
  · intro t h
    rw [← width_eq b g]
    exact of_decide_eq_true (List.all_eq_true.mp hix _ h)

theorem end_from_rows {S s m e z} (b : CaseBody S s m e z) (g : Grid) (r : Checked rows)
    (box : r.data.bounds=fixedBox m e g)
    (selected : selectedRows rows (Row.holds (fun i : Fin (columnCount b g) => 100000*column b g i.val))
      r.data.count r.data.blob) (ok : endCheck r.data=true) : False := by
  have hn := checked_dim b g r.data box
  obtain ⟨hobj,hl⟩ := Bool.and_eq_true_iff.mp ok
  have hu := r.bound (terminal_instance rows r.data (fun i => 100000*column b g i.val) (box_of_eq b g _ box) (selected_of_eq hn (fun i => 100000*column b g i) selected) (Row.eq_of_agrees hobj) (of_decide_eq_true hl))
  linarith

end AmbidextrousSofa.Radix
