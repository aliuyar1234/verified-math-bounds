import Grothendieck.Laguerre
import Grothendieck.GridBox
import Grothendieck.RadialRecurrence

namespace Grothendieck.Radial

structure Bases where
  leftDensity : GridBox
  rightDensity : GridBox
  integral : GridBox

def Bases.Valid (v : Bases) (g : ℕ) (a b : ℝ) : Prop :=
  v.leftDensity.Contains g (Real.exp (-a^2)) ∧ v.rightDensity.Contains g (Real.exp (-b^2)) ∧
  v.integral.Contains g (moment a b 0)

def baseCell (a b : ℚ) (v : Bases) : ℕ → GridBox
  | 0 => v.leftDensity.sub v.rightDensity
  | 1 => ((v.leftDensity.mulRat a).sub (v.rightDensity.mulRat b)).add v.integral
  | m+2 => ((v.leftDensity.mulRat (a^(m+2))).sub (v.rightDensity.mulRat (b^(m+2)))).add
      ((baseCell a b v m).mulRat ((m+2:ℚ)/2))

theorem baseCell_contains (a b : ℚ) {v : Bases} (g : ℕ) (hv : v.Valid g a b) (m : ℕ) :
    (baseCell a b v m).Contains g (cell a b 0 m) := by
  obtain ⟨hl,hr,hz⟩ := hv
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [cell_zero,moment_one]
    exact GridBox.sub_contains hl hr
  | one =>
    rw [cell_zero,moment_step (d:=0)]
    simpa only [baseCell,zero_add,pow_one,Nat.cast_zero,one_mul] using
      GridBox.add_contains (GridBox.sub_contains (GridBox.mulRat_contains a hl) (GridBox.mulRat_contains b hr)) hz
  | more m ih _ =>
    have hh := GridBox.add_contains (GridBox.sub_contains (GridBox.mulRat_contains (a^(m+2)) hl)
      (GridBox.mulRat_contains (b^(m+2)) hr)) (GridBox.mulRat_contains ((m+2:ℚ)/2) ih)
    convert! hh using 1
    rw [cell_zero,cell_zero]
    push_cast
    have he := moment_step (a:ℝ) b (m+1)
    push_cast at he
    linear_combination he

structure State where
  previousLeft : GridBox
  previousRight : GridBox
  left : GridBox
  right : GridBox
  interval : GridBox

def advanceValue (r : ℚ) (u m : ℕ) (v w : GridBox) : GridBox :=
  ((v.mulRat (r^2-(2*u+m+1:ℚ))).sub (w.mulRat (u+m:ℚ))).mulRat (1/(u+1:ℚ))

def updateState (a b : ℚ) (u m : ℕ) (t : State) : State :=
  ⟨t.left,t.right,advanceValue a u m t.left t.previousLeft,advanceValue b u m t.right t.previousRight,
    (((t.left.mulRat (a^2)).sub (t.right.mulRat (b^2))).sub
      (t.interval.mulRat (u+(m:ℚ)/2))).mulRat (1/(u+1:ℚ))⟩

def state (g : ℕ) (a b : ℚ) (v : Bases) (m : ℕ) : ℕ → State
  | 0 => ⟨GridBox.exactInt g 0,GridBox.exactInt g 0,
    v.leftDensity.mulRat (a^m),v.rightDensity.mulRat (b^m),baseCell a b v m⟩
  | u+1 => updateState a b u m (state g a b v m u)

noncomputable def previous (r : ℝ) (u m : ℕ) := if u=0 then 0 else value r (u-1) m

theorem next_value (r : ℝ) (u m : ℕ) :
    (u+1)*value r (u+1) m=(r^2-(2*u+m+1))*value r u m-(u+m)*previous r u m := by
  cases u with
  | zero => simp [previous,value_one]
  | succ u =>
    simp only [previous,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.cast_succ]
    linear_combination value_step r u m

private theorem advanceValue_contains (r : ℚ) {g u m : ℕ} {v w : GridBox}
    (hv : v.Contains g (value r u m)) (hw : w.Contains g (previous r u m)) :
    (advanceValue r u m v w).Contains g (value r (u+1) m) := by
  have hh := GridBox.mulRat_contains (1/(u+1:ℚ)) (GridBox.sub_contains
    (GridBox.mulRat_contains (r^2-(2*u+m+1:ℚ)) hv) (GridBox.mulRat_contains (u+m:ℚ) hw))
  convert! hh using 1
  push_cast
  field_simp
  linear_combination next_value (r:ℝ) u m

theorem state_valid (a b : ℚ) {v : Bases} (g : ℕ) (hv : v.Valid g a b) (m u : ℕ) :
    let t := state g a b v m u
    t.left.Contains g (value a u m) ∧ t.right.Contains g (value b u m) ∧
    t.interval.Contains g (cell a b u m) ∧ t.previousLeft.Contains g (previous a u m) ∧
    t.previousRight.Contains g (previous b u m) := by
  induction u with
  | zero =>
    refine ⟨?_,?_,baseCell_contains _ _ _ hv _,?_,?_⟩
    · simpa only [state,value_zero,Rat.cast_pow] using GridBox.mulRat_contains (a^m) hv.1
    · simpa only [state,value_zero,Rat.cast_pow] using GridBox.mulRat_contains (b^m) hv.2.1
    · simpa [state,previous] using GridBox.exactInt_contains g 0
    · simpa [state,previous] using GridBox.exactInt_contains g 0
  | succ u ih =>
    obtain ⟨hl,hr,hi,hpl,hpr⟩ := ih
    refine ⟨advanceValue_contains a hl hpl,advanceValue_contains b hr hpr,?_,?_,?_⟩
    · have hh := GridBox.mulRat_contains (1/(u+1:ℚ)) (GridBox.sub_contains (GridBox.sub_contains
        (GridBox.mulRat_contains (a^2) hl) (GridBox.mulRat_contains (b^2) hr))
        (GridBox.mulRat_contains (u+(m:ℚ)/2) hi))
      convert! hh using 1
      push_cast
      field_simp
      linear_combination 2*cell_raise (a:ℝ) b u m
    · simpa only [state,updateState,previous,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using hl
    · simpa only [state,updateState,previous,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using hr

theorem state_contains (a b : ℚ) {v : Bases} (g : ℕ) (hv : v.Valid g a b) (m u : ℕ) :
    (state g a b v m u).interval.Contains g (cell a b u m) := (state_valid a b g hv m u).2.2.1

end Grothendieck.Radial
