import Grothendieck.RadialBlock

namespace Grothendieck.Radial

syntax "radial_mode " ident num : command

open Lean in
macro_rules
  | `(radial_mode $name:ident $m:num) => do
    let mut entries := #[]
    let mut get ← `(fun i => Fin.elim0 i)
    let pad (n : Nat) := (if n < 10 then "0" else "")++toString n
    for j in [0:96] do
      let i := 95-j
      let b := i/8
      let block := if m.getNat==0 && b==0 then "firstEight" else "m"++pad m.getNat++"b"++pad b
      let id := mkIdent (Name.str (`Grothendieck.Radial.Data) (block++"_c"++toString (i%8)))
      get ← `(Fin.cases $id $get)
      entries := #[← `(($id).word)]++entries
    let mainCmd ← `(set_option maxRecDepth 8192 in
      noncomputable def $name : (i : Fin 96) → CertifiedColumn i.val $m := $get)
    let arrayName := mkIdent (name.getId.appendAfter "_words")
    let theoremName := mkIdent (name.getId.appendAfter "_lookup")
    let arrayCmd ← `(noncomputable def $arrayName : Array ℕ := #[$entries,*])
    let lookupCmd ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      theorem $theoremName (i : Fin 96) : ($arrayName)[i.val]?.getD 0=($name i).word := by
        fin_cases i <;> rfl)
    pure (Lean.mkNullNode #[mainCmd,arrayCmd,lookupCmd])

end Grothendieck.Radial
