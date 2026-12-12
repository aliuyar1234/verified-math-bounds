module
public import ES7.T24
public import ES7.H12
public import ES7.K10
public import ES7.F3
public import ES7.F4
public import ES7.F5
public import ES7.F6
public import ES7.F7
public import ES7.F8
public import ES7.F9
public import ES7.F10
public import ES7.F11
public import ES7.J1
public import ES7.J2
public import ES7.J3
public import ES7.J4
public import ES7.J5
public import ES7.J6
public import ES7.J7
public import ES7.J8
public import ES7.J9

/-! Each member of this family is the literal conjunction proved impossible
by one certificate. The last two branches of each split cover large h. -/
@[expose] public section
namespace ES7
def FInput (h : Nat) (v : Nat → Prop) : Prop :=
  match h with
  | 3 => F3.Inputs v
  | 4 => F4.Inputs v
  | 5 => F5.Inputs v
  | 6 => F6.Inputs v
  | 7 => F7.Inputs v
  | 8 => F8.Inputs v
  | 9 => F9.Inputs v
  | 10 => F10.Inputs v
  | 11 => F11.Inputs v
  | _ => H12.Inputs v

def JInput (h : Nat) (v : Nat → Prop) : Prop :=
  match h with
  | 1 => J1.Inputs v
  | 2 => J2.Inputs v
  | 3 => J3.Inputs v
  | 4 => J4.Inputs v
  | 5 => J5.Inputs v
  | 6 => J6.Inputs v
  | 7 => J7.Inputs v
  | 8 => J8.Inputs v
  | 9 => J9.Inputs v
  | _ => K10.Inputs v

theorem no_FInput (h : Nat) (v : Nat → Prop) : ¬ FInput h v := by
  unfold FInput
  split
  · exact F3.unsat v
  · exact F4.unsat v
  · exact F5.unsat v
  · exact F6.unsat v
  · exact F7.unsat v
  · exact F8.unsat v
  · exact F9.unsat v
  · exact F10.unsat v
  · exact F11.unsat v
  exact H12.unsat v

theorem no_JInput (h : Nat) (v : Nat → Prop) : ¬ JInput h v := by
  unfold JInput
  split
  · exact J1.unsat v
  · exact J2.unsat v
  · exact J3.unsat v
  · exact J4.unsat v
  · exact J5.unsat v
  · exact J6.unsat v
  · exact J7.unsat v
  · exact J8.unsat v
  · exact J9.unsat v
  exact K10.unsat v

end ES7
