module

public import Lean

/-! A short prefix of a column can be used without importing the rest
of the angular data. Its agreement with the complete column is checked
separately. -/
namespace Track175.Proposal
open Lean Elab Term
private meta def prefixOf (s : String) : Nat := Id.run do
  let scale : Int := 2^104
  let mut digits := Array.replicate 1200 (2^160:Int)
  if !s.isEmpty then
    for v in s.splitOn ";" do
      if let [a,b,w] := (v.splitOn ",").map (fun n => n.toInt!) then
        let mut u := scale
        let mut z := scale*a/b
        for l in [:1200] do
          digits := digits.modify l (· + w*u)
          let W := ((2*l+3)*a*z - (l+1)*b*u) / ((l+2)*b)
          u := z
          z := W
  let mut result := 0
  for i in [:1200] do
    result := (result <<< 192) + digits[1199-i]!.toNat
  return result

elab "lowWord% " stx:str : term => pure (mkRawNatLit (prefixOf stx.getString))
end Track175.Proposal
