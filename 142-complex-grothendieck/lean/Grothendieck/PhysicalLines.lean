import Grothendieck.FieldTables
import Grothendieck.EnergyEvaluation
import Grothendieck.ExpandedColumns

namespace Grothendieck.Harmonic

def sampledLine (N m v h count : ℕ) (columns : Array ℤ) (right : Array ℕ) : ℤ :=
  let r := (v+1).ascFactorial h
  fastLine m r (2*r.log2.div2) count 0 (m.factorial) (columnSum N columns right v)

theorem sampledLine_digit (N m v h count : ℕ) (s : Array ℤ) (k : Fin 97)
    (left : Fin 96 → ℕ) (right : Array ℕ) (expanded : Array ℤ)
    (he : ∀ i : Fin 96, expanded[i.val]?.getD 0=expandWord N (left i)) (table : FieldTable s k.val expanded)
    (j : Fin count) (hj : j.val<N) :
    getDigit tickRadix 0 (sampledLine N m v h count table.words right) j.val=
    (quantizedEnergy (cellNumerator s k left (fun b => right[b.val]?.getD 0) j.val v) j.val m v h:ℤ) := by
  have hh : sampledLine N m v h count table.words right=
      energyLine m v h count 0 (columnSum N table.words right v) := by
    simpa only [sampledLine,Nat.zero_add,Nat.one_ascFactorial] using fastLine_eq m v h count 0 (columnSum N table.words right v)
  rw [hh,energyLine_digit,Nat.zero_add,columnSum_eq]
  have hc (b : Fin 96) := (table.checked b).trans (fieldSum_eq s k expanded b)
  rw [projectedColumn_eq _ _ _ _ _ _ _ he hc]
  rw [show getDigit productRadix productBias (projectionWord N s k left (fun b => right[b.val]?.getD 0) v) j.val=_
      from projectionWord_digit N s k left (fun b => right[b.val]?.getD 0) v ⟨j.val,hj⟩]

structure CertifiedLine (N m v h count : ℕ) (columns : Array ℤ) (right : Array ℕ) where
  word : ℤ
  checked : word=sampledLine N m v h count columns right

elab "line_value " N:num m:num v:num h:num count:num cols:term " with " right:term : term => do
  let l ← NumeralArrays.ints cols 96
  let r ← NumeralArrays.nats right 96
  pure (Lean.mkIntLit (sampledLine N.getNat m.getNat v.getNat h.getNat count.getNat l r))

syntax "spectrum_line " ident num num num num num ident ident : command

open Lean in
macro_rules
  | `(spectrum_line $name:ident $N:num $m:num $v:num $h:num $count:num $cols:ident $right:ident) => do
    let wordName := mkIdent (name.getId.appendAfter "_word")
    let w ← `(noncomputable def $wordName : ℤ := line_value $N:num $m:num $v:num $h:num $count:num ($cols).words with $right)
    let cert ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : CertifiedLine $N $m $v $h $count ($cols).words $right := ⟨$wordName,by decide +kernel⟩)
    pure (Lean.mkNullNode #[w,cert])

end Grothendieck.Harmonic
