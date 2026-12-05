import Lean

namespace Grothendieck.BinaryLiteral

/-- Assemble stored integer limbs. Keeping the pieces separate also bounds the
size of decimal literals emitted by the optional C output of the Lean build. -/
@[noinline] def joinNat (width upper lower : Nat) : Nat := (upper <<< width)+lower

private def limbs (level width value : Nat) : Lean.Expr :=
  match level with
  | 0 => Lean.mkNatLit value
  | k+1 =>
    let half := width/2
    Lean.mkApp3 (Lean.mkConst ``joinNat) (Lean.mkNatLit half)
      (limbs k half (value >>> half)) (limbs k half (value % (1 <<< half)))

def nat (value : Nat) : Lean.Expr :=
  let chunks := (value.log2+1536)/1536
  let level := if chunks≤1 then 0 else (chunks-1).log2+1
  limbs level (1536*(2^level)) value

def int : Int → Lean.Expr
  | .ofNat n => Lean.mkApp (Lean.mkConst ``Int.ofNat) (nat n)
  | .negSucc n => Lean.mkApp (Lean.mkConst ``Int.negSucc) (nat n)

end Grothendieck.BinaryLiteral
