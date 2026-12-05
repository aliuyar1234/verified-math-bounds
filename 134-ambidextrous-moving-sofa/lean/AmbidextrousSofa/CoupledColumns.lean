import AmbidextrousSofa.PointRows

namespace AmbidextrousSofa
open Set MeasureTheory Slices Schedule Radix

def axisWeight (a : Nat) (right : Bool) : ℚ := if right then si (firstAngle a) else co (firstAngle a)
def axisRate (a : Nat) (right : Bool) : ℚ := axisWeight a (!right)/axisWeight a right

theorem axisWeight_pos (a : Nat) (right : Bool) : 0<axisWeight a right := by
  cases right
  · exact (table _).1
  · exact (table _).2.2.1

theorem axisRate_pos (a : Nat) (right : Bool) : 0<axisRate a right :=
  div_pos (axisWeight_pos a _) (axisWeight_pos a _)

noncomputable def axisColumn {S s m e z} (b : CaseBody S s m e z) (grid : Grid) (j : Nat) (right : Bool) :=
  column b grid (supportIndex grid j right)/(axisWeight (rosterAngle m e grid j) right:ℝ)

theorem axisColumn_eq {S s m e z} (b : CaseBody S s m e z) (grid : Grid) {j : Nat}
    (hj : j<(meshAngles grid m e).length) (right : Bool) :
    let a := rosterAngle m e grid j
    axisColumn b grid j right=axisSupport (framed s z (48≤a)) right (axisRate a right:ℝ) := by
  let a := rosterAngle m e grid j
  let k := firstAngle a
  let body := framed_body (finitePoseBody b.toFinitePoses) (48≤a)
  have hc : 0<(co k:ℝ) := by exact_mod_cast (table k).1
  have hs : 0<(si k:ℝ) := by exact_mod_cast (table k).2.2.1
  obtain ⟨hl,hr⟩ := axes_eq_walls body hc hs
  unfold axisColumn
  rw [column_support b grid hj]
  cases right with
  | false =>
    change _ = axisSupport (framed s z (48≤a)) false ((si k/co k:ℚ):ℝ)
    rw [Rat.cast_div]
    exact hl.symm
  | true =>
    change _ = axisSupport (framed s z (48≤a)) true ((co k/si k:ℚ):ℝ)
    rw [Rat.cast_div]
    exact hr.symm

theorem coupled_rows {S s m e z} (b : CaseBody S s m e z) (g : Grid) {j k : Nat}
    (hj : j<(meshAngles g m e).length) (hk : k<(meshAngles g m e).length) (right : Bool)
    (same : decide (48≤rosterAngle m e g j)=decide (48≤rosterAngle m e g k))
    (ord : axisRate (rosterAngle m e g j) right ≤ axisRate (rosterAngle m e g k) right) :
    let t := (axisRate (rosterAngle m e g j) right:ℝ)
    let u := (axisRate (rosterAngle m e g k) right:ℝ)
    axisColumn b g j right ≤ axisColumn b g k right ∧
    axisColumn b g k right-axisColumn b g j right ≤ u-t ∧ axisColumn b g k right/u ≤ axisColumn b g j right/t := by
  dsimp only
  rw [axisColumn_eq b g hj,axisColumn_eq b g hk]
  rw [same]
  apply axis_support_rows (framed_body (finitePoseBody b.toFinitePoses) _) right
  · exact_mod_cast axisRate_pos _ _
  · exact_mod_cast ord

theorem coupled_triple {S s m e z} (b : CaseBody S s m e z) (g : Grid) {j k l : Nat}
    (hj : j<(meshAngles g m e).length) (hk : k<(meshAngles g m e).length) (hl : l<(meshAngles g m e).length)
    (right : Bool) (same : decide (48≤rosterAngle m e g j)=decide (48≤rosterAngle m e g k))
    (same' : decide (48≤rosterAngle m e g k)=decide (48≤rosterAngle m e g l))
    (ord : axisRate (rosterAngle m e g j) right < axisRate (rosterAngle m e g k) right)
    (ord' : axisRate (rosterAngle m e g k) right < axisRate (rosterAngle m e g l) right) :
    let t := (axisRate (rosterAngle m e g j) right:ℝ)
    let u := (axisRate (rosterAngle m e g k) right:ℝ)
    let v := (axisRate (rosterAngle m e g l) right:ℝ)
    (v-u)*axisColumn b g j right+(u-t)*axisColumn b g l right ≤ (v-t)*axisColumn b g k right := by
  dsimp only
  rw [axisColumn_eq b g hj,axisColumn_eq b g hk,axisColumn_eq b g hl]
  rw [same,same']
  apply axis_support_triple (framed_body (finitePoseBody b.toFinitePoses) _) right
  · exact_mod_cast ord
  · exact_mod_cast ord'

theorem cross_columns {S s m e z} (b : CaseBody S s m e z) (g : Grid) {j k : Nat}
    (hj : j<(meshAngles g m e).length) (hk : k<(meshAngles g m e).length) (right : Bool)
    (h₁ : rosterAngle m e g j<48) (h₂ : 48≤rosterAngle m e g k) :
    axisColumn b g j right+axisColumn b g k right ≤ z := by
  rw [axisColumn_eq b g hj,axisColumn_eq b g hk]
  simp only [decide_eq_false h₁.not_ge,decide_eq_true h₂]
  exact cross_body_support (finitePoseBody b.toFinitePoses) right _ _

end AmbidextrousSofa
