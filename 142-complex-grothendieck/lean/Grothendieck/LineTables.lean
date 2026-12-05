import Grothendieck.PhysicalLines

namespace Grothendieck.Harmonic

structure LineBlock (N m h K start size : ℕ) (columns : Array ℤ) (right : Array ℕ) where
  words : Array ℤ
  checked : ∀ i : Fin size, words[i.val]?.getD 0=
    sampledLine N m (start+i.val) h (K-(start+i.val)) columns right

elab "line_numbers " N:num m:num h:num K:num start:num size:num cols:term " with " r:term : term => do
  let l ← NumeralArrays.ints cols 96
  let right ← NumeralArrays.nats r 96
  let nums := (List.range size.getNat).map fun i =>
    let v := start.getNat+i
    Lean.mkIntLit (sampledLine N.getNat m.getNat v h.getNat (K.getNat-v) l right)
  Lean.Meta.mkArrayLit (Lean.mkConst ``Int) nums

syntax "spectrum_block " ident num num num num num num ident ident : command

open Lean in
macro_rules
  | `(spectrum_block $name:ident $N:num $m:num $h:num $K:num $start:num $size:num $cols:ident $right:ident) => do
    let words := mkIdent (name.getId.appendAfter "_words")
    let numbers ← `(noncomputable def $words : Array ℤ :=
      line_numbers $N:num $m:num $h:num $K:num $start:num $size:num ($cols).words with $right)
    let proof ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : LineBlock $N $m $h $K $start $size ($cols).words $right := ⟨$words,by
        intro i
        fin_cases i <;> decide +kernel⟩)
    pure (Lean.mkNullNode #[numbers,proof])

end Grothendieck.Harmonic
