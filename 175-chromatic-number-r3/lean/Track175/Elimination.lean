module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Symmetric fraction-free elimination. Store the upper triangle row by
row. A row starts with its diagonal, followed by its entries to the right.
An error in a division or the triangular shape causes a failed check. -/
namespace Track175.Elimination

abbrev Rows := List (List ℤ)

def divExact (d x : ℤ) : Option ℤ :=
  if x % d = 0 then some (x/d) else none

def row (d a b : ℤ) : List ℤ → List ℤ → Option (List ℤ)
  | [], [] => some []
  | v::vs, t::ts => do
    let x ← divExact d (a*t-b*v)
    let xs ← row d a b vs ts
    return x::xs
  | _, _ => none

def reduce (d a : ℤ) : List ℤ → Rows → Option Rows
  | [], [] => some []
  | b::bs, r::rs => do
    let z ← row d a b (b::bs) r
    let zs ← reduce d a bs rs
    return z::zs
  | _, _ => none

def check : ℕ → ℤ → Rows → Bool
  | 0, _, [] => true
  | n+1, d, (a::v)::rs =>
    if 0 < a then
      match reduce d a v rs with
      | some zs => check n a zs
      | none => false
    else false
  | _, _, _ => false

end Track175.Elimination
