import Lean

namespace Grothendieck

open Lean Meta Elab Term

def storedInt (e : Expr) : TermElabM Int := do
  let value ← whnf e
  let magnitude (a : Expr) : TermElabM Nat := do
    let some n ← getNatValue? (← whnf a) | throwError "expected an integer magnitude"
    return n
  match_expr value with
  | Int.ofNat a => return .ofNat (← magnitude a)
  | Int.negSucc a => return .negSucc (← magnitude a)
  | _ => throwError "expected an integer numeral"

end Grothendieck
