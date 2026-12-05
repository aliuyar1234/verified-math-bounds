import Grothendieck.NatEnergyLine

namespace Grothendieck.Harmonic

def validScales (m : ℕ) : List (ℕ×ℕ) → ℕ → ℕ → Bool
  | [],_,_ => true
  | (f,b)::xs,u,a => decide (f=a ∧ 2^b≤f ∧ f<2^(b+1)) &&
      validScales m xs (u+1) (f*(u+m+1)/(u+1))

private theorem scaleNext (u m : ℕ) :
    (u+1).ascFactorial m*(u+m+1)/(u+1)=(u+2).ascFactorial m := by
  rw [show u+m+1=u+1+m by omega,Nat.mul_comm,← Nat.succ_ascFactorial,
    Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

def scaleLine (right rp : ℕ) : ℕ → List (ℕ×ℕ) → ℕ → ℕ
  | 0,_,_ => 0
  | _+1,[],_ => 0
  | n+1,(f,b)::xs,w =>
    let x := w%2^320
    let a := (x-2^319)+(2^319-x)
    let e := ((a*a) <<< (100+2*b.div2+rp))/((f*right) <<< 546)
    e+((scaleLine right rp n xs (w >>> 320)) <<< 200)

set_option maxRecDepth 8192 in
theorem scaleLine_eq (m right rp n : ℕ) (xs : List (ℕ×ℕ)) (u w : ℕ)
    (hlen : n≤xs.length) (hv : validScales m xs u ((u+1).ascFactorial m)=true) :
    scaleLine right rp n xs w = nEnergyLine m right rp n u ((u+1).ascFactorial m) w := by
  induction n generalizing xs u w with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp at hlen
    | cons h xs =>
      obtain ⟨f,b⟩ := h
      simp only [validScales,Bool.and_eq_true,decide_eq_true_eq] at hv
      rcases hv with ⟨⟨rfl,lo,hi⟩,rest⟩
      have hb := (Nat.log2_eq_iff (Nat.ascFactorial_pos u m).ne').2 ⟨lo,hi⟩
      rw [scaleNext] at rest
      have he := ih xs (u+1) (w >>> 320) (Nat.le_of_succ_le_succ hlen) rest
      rw [← hb]
      unfold scaleLine nEnergyLine
      simp only [scaleNext,he]

structure ScaleTable (m : ℕ) where
  values : List (ℕ×ℕ)
  length : values.length=610
  checked : validScales m values 0 m.factorial=true

def scaleListLine (m h N v count : ℕ) (values : List (ℕ×ℕ)) (cols : Array ℤ) (right : Array ℕ) : ℤ :=
  let r := (v+1).ascFactorial h
  match listProjection N v cols right with
  | .ofNat n => scaleLine r (2*r.log2.div2) count values n
  | .negSucc n => fastLine m r (2*r.log2.div2) count 0 m.factorial (.negSucc n)

theorem scaleListLine_eq (N m v h count : ℕ) (f : ScaleTable m) (cols : Array ℤ) (right : Array ℕ)
    (hk : count≤610) (hc : cols.size=96) (hr : right.size=96) :
    scaleListLine m h N v count f.values cols right=sampledLine N m v h count cols right := by
  rw [← natListLine_eq _ _ _ _ _ _ _ hc hr,natListLine,scaleListLine]
  cases listProjection N v cols right with
  | negSucc n => rfl
  | ofNat n =>
    have hv : validScales m f.values 0 ((0+1).ascFactorial m)=true := by
      simpa only [Nat.zero_add,Nat.one_ascFactorial] using f.checked
    apply congrArg Int.ofNat
    simpa only [Nat.zero_add,Nat.one_ascFactorial] using
      scaleLine_eq m ((v+1).ascFactorial h) (2*((v+1).ascFactorial h).log2.div2) count f.values 0 n
        (f.length.symm ▸ hk) hv

open Lean Elab Term in
elab "scale_values " m:num : term => do
  let values := (List.range 610).map fun u =>
    let f := (u+1).ascFactorial m.getNat
    (f,f.log2)
  return toExpr values

syntax "scale_table " ident num : command

open Lean in
macro_rules
  | `(scale_table $name:ident $m:num) => do
    let vals := mkIdent (name.getId.appendAfter "_values")
    let numbers ← `(set_option maxRecDepth 8192 in
      noncomputable def $vals : List (ℕ×ℕ) := scale_values $m:num)
    let cert ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : ScaleTable $m := ⟨$vals,by decide +kernel,by decide +kernel⟩)
    pure (Lean.mkNullNode #[numbers,cert])

end Grothendieck.Harmonic
