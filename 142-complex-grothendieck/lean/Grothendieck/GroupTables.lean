import Grothendieck.ProjectionGroups
import Grothendieck.ModeBank
import Grothendieck.StoredInteger

namespace Grothendieck.Harmonic

structure ProjectionGroup (N start size : ℕ) (cols : Array ℤ) (right : Array ℕ) where
  word : ℤ
  checked : word=groupProjection N start size cols right

def groupedLine (N m v h count : ℕ) (w : ℤ) (i : ℕ) :=
  let r := (v+1).ascFactorial h
  fastLine m r (2*r.log2.div2) count 0 m.factorial (groupRead N w i)

def ProjectionGroup.lines {N start size : ℕ} {cols : Array ℤ} {right : Array ℕ}
    (g : ProjectionGroup N start size cols right) (hcols : FieldBound N cols) (m h K : ℕ)
    (w : Array ℤ) (hw : ∀ i : Fin size,w[i.val]?.getD 0=groupedLine N m (start+i.val) h (K-(start+i.val)) g.word i.val) :
    LineBlock N m h K start size cols right := ⟨w,by
    intro i
    rw [hw i,groupedLine,g.checked,groupProjection_read N start size cols right hcols i]
    rfl⟩

open Lean Elab Term in
elab "group_value " N:num start:num size:num cols:term " with " r:term : term => do
  let l ← NumeralArrays.ints cols 96
  let a ← NumeralArrays.nats r 96
  return mkIntLit (groupProjection N.getNat start.getNat size.getNat l a)

open Lean Elab Term in
elab "group_lines " N:num m:num h:num K:num start:num size:num group:term : term => do
  let w ← storedInt (← elabTerm group (some (mkConst ``Int)))
  let nums := (List.range size.getNat).map fun i =>
    let v := start.getNat+i
    mkIntLit (groupedLine N.getNat m.getNat v h.getNat (K.getNat-v) w i)
  Meta.mkArrayLit (mkConst ``Int) nums

syntax "grouped_block " ident num num num num num num ident ident ident : command
syntax "grouped_bank " ident num num num num ident ident : command

open Lean in
macro_rules
  | `(grouped_block $name:ident $N:num $m:num $h:num $K:num $start:num $size:num $cols:ident $right:ident $bound:ident) => do
    let proj := mkIdent (name.getId.appendAfter "_projection")
    let nums := mkIdent (name.getId.appendAfter "_words")
    let checked := mkIdent (name.getId.appendAfter "_group")
    let x ← `(noncomputable def $proj : ℤ := group_value $N:num $start:num $size:num ($cols).words with $right)
    let cert ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $checked : ProjectionGroup $N $start $size ($cols).words $right := ⟨$proj,by decide +kernel⟩)
    let arr ← `(noncomputable def $nums : Array ℤ := group_lines $N:num $m:num $h:num $K:num $start:num $size:num $proj)
    let out ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : LineBlock $N $m $h $K $start $size ($cols).words $right :=
        ($checked).lines $bound $m $h $K $nums (by intro i; fin_cases i <;> decide +kernel))
    pure (Lean.mkNullNode #[x,cert,arr,out])
  | `(grouped_bank $name:ident $N:num $m:num $h:num $K:num $cols:ident $right:ident) => do
    let bound := mkIdent (name.getId.appendAfter "_bounded")
    let boundProof ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      theorem $bound : FieldBound $N ($cols).words := by intro j; fin_cases j <;> decide +kernel)
    let mut cmds := #[boundProof]
    let mut names := #[]
    for j in [0:(K.getNat+31)/32] do
      let start := Syntax.mkNumLit (32*j).repr
      let size := Syntax.mkNumLit (min 32 (K.getNat-32*j)).repr
      let block := mkIdent (name.getId.appendAfter ("_b"++toString j))
      cmds := cmds.push (← `(grouped_block $block $N:num $m:num $h:num $K:num $start:num $size:num $cols $right $bound))
      names := names.push block
    let some last := names.back? | Macro.throwError "expected a positive cutoff"
    let mut out ← `(LineBlock.range $last)
    for id in names.pop.reverse do
      out ← `(CheckedRange.append (LineBlock.range $id) $out)
    let cert ← `(noncomputable def $name : CheckedRange $N $m $h $K 0 $K ($cols).words $right := $out)
    pure (Lean.mkNullNode (cmds.push cert))

end Grothendieck.Harmonic
