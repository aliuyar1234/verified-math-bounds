import Grothendieck.NatEnergyLine
import Grothendieck.ModeBank

namespace Grothendieck.Harmonic

elab "list_line_numbers " N:num m:num h:num K:num start:num size:num cols:term " with " r:term : term => do
  let l ← NumeralArrays.ints cols 96
  let right ← NumeralArrays.nats r 96
  let nums := (List.range size.getNat).map fun i =>
    let v := start.getNat+i
    Lean.mkIntLit (natListLine N.getNat m.getNat v h.getNat (K.getNat-v) l right)
  Lean.Meta.mkArrayLit (Lean.mkConst ``Int) nums

syntax "list_block " ident num num num num num num ident ident ident ident : command

open Lean in
macro_rules
  | `(list_block $name:ident $N:num $m:num $h:num $K:num $start:num $size:num $cols:ident $right:ident $hc:ident $hr:ident) => do
    let words := mkIdent (name.getId.appendAfter "_words")
    let numbers ← `(noncomputable def $words : Array ℤ :=
      list_line_numbers $N:num $m:num $h:num $K:num $start:num $size:num ($cols).words with $right)
    let proof ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : LineBlock $N $m $h $K $start $size ($cols).words $right := ⟨$words,by
        intro i
        apply Eq.trans _ (natListLine_eq _ _ _ _ _ _ _ $hc $hr)
        fin_cases i <;> decide +kernel⟩)
    pure (Lean.mkNullNode #[numbers,proof])

syntax "list_bank " ident num num num num ident ident : command

open Lean in
macro_rules
  | `(list_bank $name:ident $N:num $m:num $h:num $K:num $cols:ident $right:ident) => do
    let hcols := mkIdent (name.getId.appendAfter "_field_length")
    let hright := mkIdent (name.getId.appendAfter "_radial_length")
    let hc ← `(private theorem $hcols : ($cols).words.size=96 := by decide +kernel)
    let hr ← `(private theorem $hright : ($right).size=96 := by decide +kernel)
    let mut cmds := #[hc,hr]
    let mut names := #[]
    for j in [0:(K.getNat+31)/32] do
      let start := Syntax.mkNumLit (32*j).repr
      let size := Syntax.mkNumLit (min 32 (K.getNat-32*j)).repr
      let block := mkIdent (name.getId.appendAfter ("_b"++toString j))
      cmds := cmds.push (← `(list_block $block $N:num $m:num $h:num $K:num $start:num $size:num $cols $right $hcols $hright))
      names := names.push block
    let some last := names.back? | Macro.throwError "expected a positive cutoff"
    let mut out ← `(LineBlock.range $last)
    for id in names.pop.reverse do
      out ← `(CheckedRange.append (LineBlock.range $id) $out)
    let cert ← `(noncomputable def $name : CheckedRange $N $m $h $K 0 $K ($cols).words $right := $out)
    pure (Lean.mkNullNode (cmds.push cert))

end Grothendieck.Harmonic
