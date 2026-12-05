import Grothendieck.ColumnAggregation
import Grothendieck.RadialMode
import Grothendieck.ExpandedColumns

namespace Grothendieck.Harmonic

syntax "radial_input " ident : command
syntax "witness_banks " ident ident ident num num : command

open Lean in
macro_rules
  | `(radial_input $name:ident) => do
    let mut out ← `(fun i => Fin.elim0 i)
    for j in [0:50] do
      let m := 49-j
      let pad := (if m<10 then "0" else "")++toString m
      let id := mkIdent (Name.str (`Grothendieck.Radial.Data) ("mode"++pad))
      out ← `(Fin.cases $id $out)
    `(set_option maxRecDepth 8192 in
      noncomputable def $name : RadialInput := $out)
  | `(witness_banks $name:ident $t:ident $s:ident $row:num $cut:num) => do
    let pad (i : Nat) := (if i<10 then "0" else "")++toString i
    let radial (label : String) := mkIdent (Name.str (`Grothendieck.Radial.Data) label)
    let cellData (label : String) := mkIdent (Name.str (`Grothendieck.Harmonic.Data) label)
    let mut cmds := #[]
    let mut words := #[]
    let mut values := #[]
    for k in [0:97] do
      let m := k-48+(48-k)
      let h := k-49+(49-k)
      let n := Syntax.mkNumLit k.repr
      let left := radial ("mode"++pad m)
      let right := radial ("mode"++pad h)
      let rightWords := radial ("mode"++pad h++"_words")
      let rightLookup := radial ("mode"++pad h++"_lookup")
      let expanded := radial ("expanded"++pad m)
      let expandedWords := radial ("expanded"++pad m++"_words")
      let expandedLookup := radial ("expanded"++pad m++"_lookup")
      let id := "row"++toString row.getNat++"k"++pad k
      let bank := cellData id
      let field := cellData (if row.getNat==21 && k==48 then "angular21Mode0" else id++"_field")
      let value := mkIdent (name.getId.appendAfter ("_m"++toString k))
      cmds := cmds.push (← `(set_option maxRecDepth 8192 in
        noncomputable def $value : PhysicalMode $t $s $n $cut :=
          modeValuesOfRange $s $n (fun i => ($left i).word) (fun i => ($right i).word) $cut (by decide)
            $expandedWords (fun i => ($expandedLookup i).trans (($expanded i).checked)) $field $rightWords
            $rightLookup $bank))
      words := words.push (← `(($bank).word))
      values := values.push value
    let mut select ← `(fun i => Fin.elim0 i)
    for value in values.reverse do
      select ← `(Fin.cases $value $select)
    let raw := mkIdent (name.getId.appendAfter "_raw")
    let modes := mkIdent (name.getId.appendAfter "_modes")
    cmds := cmds.push (← `(noncomputable def $raw : Array (ℕ → ℤ) := #[$words,*]))
    cmds := cmds.push (← `(set_option maxRecDepth 8192 in
      noncomputable def $modes : (k : Fin 97) → PhysicalMode $t $s k $cut := $select))
    let cert ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : BankArray $t $s $cut := ⟨$raw,$modes,by intro k; fin_cases k <;> rfl⟩)
    pure (Lean.mkNullNode (cmds.push cert))

end Grothendieck.Harmonic
