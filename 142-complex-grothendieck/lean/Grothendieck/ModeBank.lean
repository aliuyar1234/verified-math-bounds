import Grothendieck.LineTables

namespace Grothendieck.Harmonic

structure CheckedRange (N m h K start size : ℕ) (columns : Array ℤ) (right : Array ℕ) where
  word : ℕ → ℤ
  correct : ∀ v<size, word v=sampledLine N m (start+v) h (K-(start+v)) columns right

def LineBlock.range {N m h K start size : ℕ} {cols : Array ℤ} {r : Array ℕ}
    (b : LineBlock N m h K start size cols r) : CheckedRange N m h K start size cols r :=
  ⟨fun i => b.words[i]?.getD 0,fun _ hv => b.checked ⟨_,hv⟩⟩

def CheckedRange.append {N m h K start a b : ℕ} {cols : Array ℤ} {r : Array ℕ}
    (x : CheckedRange N m h K start a cols r) (y : CheckedRange N m h K (start+a) b cols r) :
    CheckedRange N m h K start (a+b) cols r where
  word v := if v<a then x.word v else y.word (v-a)
  correct v hv := by
    by_cases h : v<a
    · simpa only [ite_eq_left h] using x.correct v h
    · rw [ite_eq_right h,y.correct _ (by omega : v-a<b),show start+a+(v-a)=start+v by omega]

theorem CheckedRange.digit {N m h K : ℕ} (s : Array ℤ) (k : Fin 97)
    (left : Fin 96 → ℕ) (right : Array ℕ) (expanded : Array ℤ)
    (he : ∀ i : Fin 96, expanded[i.val]?.getD 0=expandWord N (left i)) (table : FieldTable s k.val expanded)
    (data : CheckedRange N m h K 0 K table.words right)
    {u v : ℕ} (hv : v<K) (hu : u<K-v) (hN : u<N) :
    getDigit tickRadix 0 (data.word v) u=
    (quantizedEnergy (cellNumerator s k left (fun b => right[b.val]?.getD 0) u v) u m v h:ℤ) := by
  rw [data.correct v hv,Nat.zero_add]
  exact sampledLine_digit N m v h (K-v) s k left right expanded he table ⟨u,hu⟩ hN

syntax "spectrum_bank " ident num num num num ident ident : command

open Lean in
macro_rules
  | `(spectrum_bank $name:ident $N:num $m:num $h:num $K:num $cols:ident $right:ident) => do
    let mut cmds := #[]
    let mut names := #[]
    for j in [0:(K.getNat+31)/32] do
      let start := Syntax.mkNumLit (32*j).repr
      let size := Syntax.mkNumLit (min 32 (K.getNat-32*j)).repr
      let block := mkIdent (name.getId.appendAfter ("_b"++toString j))
      cmds := cmds.push (← `(spectrum_block $block $N:num $m:num $h:num $K:num $start:num $size:num $cols $right))
      names := names.push block
    let some last := names.back? | Macro.throwError "expected a positive cutoff"
    let mut out ← `(LineBlock.range $last)
    for id in names.pop.reverse do
      out ← `(CheckedRange.append (LineBlock.range $id) $out)
    let cert ← `(noncomputable def $name : CheckedRange $N $m $h $K 0 $K ($cols).words $right := $out)
    pure (Lean.mkNullNode (cmds.push cert))

end Grothendieck.Harmonic
