import Lean

namespace Grothendieck.NumeralArrays

def natAt (xs : Array Nat) (i : Nat) := xs[i]?.getD 0
def intAt (xs : Array Int) (i : Nat) := xs[i]?.getD 0

open Lean Meta Elab Term

/-- Read fixed numerals from an earlier proof table to propose the next table.
Each caller separately checks the proposed result using the kernel. -/
def nats (stx : Syntax) (count : Nat) : TermElabM (Array Nat) := do
  let e ← elabTerm stx (some (mkApp (mkConst ``Array [.zero]) (mkConst ``Nat)))
  (Array.range count).mapM fun i => do
    let x := mkApp2 (mkConst ``natAt) e (mkNatLit i)
    let some v ← getNatValue? (← whnf x) | throwError "expected a stored natural number"
    return v

def ints (stx : Syntax) (count : Nat) : TermElabM (Array Int) := do
  let e ← elabTerm stx (some (mkApp (mkConst ``Array [.zero]) (mkConst ``Int)))
  (Array.range count).mapM fun i => do
    let x := mkApp2 (mkConst ``intAt) e (mkNatLit i)
    let y ← whnf x
    let decode (a : Expr) : TermElabM Nat := do
      let some n ← getNatValue? (← whnf a) | throwError "expected an integer magnitude"
      return n
    match_expr y with
    | Int.ofNat a => return .ofNat (← decode a)
    | Int.negSucc a => return .negSucc (← decode a)
    | _ => throwError "expected a stored integer"

end Grothendieck.NumeralArrays
