module

public import Lean

/-! Untrusted producers of natural-number literals. No computed proposition
or proof is imported. The arithmetic tests are evaluated by the kernel. -/
namespace Track175.Proposal
open Lean Elab Term

private meta def word (a b : Int) : Nat := Id.run do
  let s : Int := 2^104
  let mut u := s
  let mut v := s*a/b
  let mut blocks := #[]
  for l in [:16385] do
    blocks := blocks.push (u+s).toNat
    let w := ((2*l+3)*a*v - (l+1)*b*u) / ((l+2)*b)
    u := v
    v := w
  let mut shift := 192
  for _ in [:15] do
    let mut next := #[]
    for i in [:(blocks.size+1)/2] do
      next := next.push (blocks[2*i]! + (blocks[2*i+1]?.getD 0 <<< shift))
    blocks := next
    shift := shift*2
  return blocks[0]!


end Track175.Proposal

namespace Track175.Proposal
open Lean Elab Term

private meta def angles (stx : TSyntax `str) : List (Int × Int × Int) :=
  (stx.getString.splitOn ";").map fun s =>
    match (s.splitOn ",").map (fun v => v.toInt!) with
    | [a,b,w] => (a,b,w)
    | _ => (0,0,0)

private meta def propose (a b : Int) := if a.natAbs == b.natAbs then 0 else word a b

elab "columns% " stx:str : term => do
  let mut e := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
  for (a,b,_) in (angles stx).reverse do
    e := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkRawNatLit (propose a b)) e
  pure e

elab "weightedColumns% " stx:str : term => do
  let base : Nat := 2^192
  let off : Int := (2^104:Nat)*((base^16385-1)/(base-1))
  let mut z : Int := 0
  for (a,b,w) in angles stx do
    let y := propose a b
    if y != 0 then z := z + w * ((y:Int)-off)
  match z with
  | .ofNat n => pure (mkApp (mkConst ``Int.ofNat) (mkRawNatLit n))
  | .negSucc n => pure (mkApp (mkConst ``Int.negSucc) (mkRawNatLit n))

end Track175.Proposal
