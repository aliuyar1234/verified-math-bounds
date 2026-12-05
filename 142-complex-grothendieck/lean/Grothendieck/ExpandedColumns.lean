import Grothendieck.AngularColumns
import Grothendieck.NumeralArrays
import Grothendieck.ColumnProposal

namespace Grothendieck.Harmonic

structure ExpandedColumn (m : ℕ) {i : ℕ} (column : Radial.CertifiedColumn i m) where
  word : ℤ
  checked : word=expandWord (Radial.columnCount m) column.word

elab "expanded_array " data:ident m:num : term => do
  let values ← NumeralArrays.nats data 96
  let words := values.toList.map (fun x => Lean.mkIntLit (expandWord (Radial.columnCount m.getNat) x))
  Lean.Meta.mkArrayLit (Lean.mkConst ``Int) words

syntax "expand_mode " ident ident num : command

open Lean in
macro_rules
  | `(expand_mode $name:ident $physical:ident $m:num) => do
    let arrayName := mkIdent (name.getId.appendAfter "_words")
    let physArray := mkIdent (physical.getId.appendAfter "_words")
    let physLookup := mkIdent (physical.getId.appendAfter "_lookup")
    let proofName := mkIdent (name.getId.appendAfter "_correct")
    let theoremName := mkIdent (name.getId.appendAfter "_lookup")
    let arrayCmd ← `(noncomputable def $arrayName : Array ℤ := expanded_array $physArray $m:num)
    let proofCmd ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      theorem $proofName (i : Fin 96) : ($arrayName)[i.val]?.getD 0=
          expandWord (Radial.columnCount $m) (($physArray)[i.val]?.getD 0) := by
        fin_cases i <;> decide +kernel)
    let mainCmd ← `(noncomputable def $name (i : Fin 96) : ExpandedColumn $m ($physical i) :=
      ⟨($arrayName)[i.val]?.getD 0,($proofName i).trans (congrArg (expandWord _) ($physLookup i))⟩)
    let lookupCmd ← `(theorem $theoremName (i : Fin 96) : ($arrayName)[i.val]?.getD 0=($name i).word := rfl)
    pure (Lean.mkNullNode #[arrayCmd,proofCmd,mainCmd,lookupCmd])

end Grothendieck.Harmonic
