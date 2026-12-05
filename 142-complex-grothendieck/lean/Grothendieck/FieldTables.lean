import Grothendieck.EnergyLines
import Grothendieck.NumeralArrays
import Lean.Elab.BuiltinNotation

open Finset
namespace Grothendieck.Harmonic

def sumIndices (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sumIndices f n+f n

theorem sumIndices_eq (f : ℕ → ℤ) (n : ℕ) : sumIndices f n=∑ i∈range n,f i := by
  induction n with
  | zero => simp [sumIndices]
  | succ n ih => rw [sumIndices,ih,sum_range_succ]

def fieldSum (s : Array ℤ) (k : ℕ) (left : Array ℤ) (j : ℕ) : ℤ :=
  sumIndices (fun i => (left[i]?.getD 0)*field s i j k) 96

theorem fieldSum_eq (s : Array ℤ) (k : Fin 97) (left : Array ℤ) (j : Fin 96) :
    fieldSum s k.val left j.val=fieldColumn s k (fun i => left[i.val]?.getD 0) j := by
  simp only [fieldSum,fieldColumn,sumIndices_eq]
  rw [← Fin.sum_univ_eq_sum_range]

def fastOffset (n : ℕ) := productBias*(productRadix^n-1)/(productRadix-1)

set_option exponentiation.threshold 800 in
theorem fastOffset_eq (n : ℕ) : fastOffset n=offset productRadix productBias n := by
  have hh (j : ℕ) : offset productRadix productBias j*(productRadix-1)=productBias*(productRadix^j-1) := by
    induction j with
    | zero => simp [offset]
    | succ j ih =>
      rw [offset,pow_succ]
      linear_combination productRadix*ih
  rw [fastOffset,← hh,Int.mul_ediv_cancel _ (by decide : productRadix-1≠0)]

def columnSum (N : ℕ) (columns : Array ℤ) (right : Array ℕ) (v : ℕ) :=
  sumIndices (fun j => (columns[j]?.getD 0)*Radial.columnDigit (right[j]?.getD 0) v) 96+
    fastOffset N

theorem columnSum_eq (N : ℕ) (cols : Array ℤ) (right : Array ℕ) (v : ℕ) :
    columnSum N cols right v=projectedColumn N (fun j => cols[j.val]?.getD 0) (fun j => right[j.val]?.getD 0) v := by
  simp only [columnSum,projectedColumn,sumIndices_eq,fastOffset_eq]
  rw [← Fin.sum_univ_eq_sum_range]

structure FieldTable (s : Array ℤ) (k : ℕ) (input : Array ℤ) where
  words : Array ℤ
  checked : ∀ j : Fin 96, words[j.val]?.getD 0=fieldSum s k input j.val

elab "field_array " shifts:ident k:num data:ident : term => do
  let s ← NumeralArrays.ints shifts 96
  let left ← NumeralArrays.ints data 96
  let v := (List.range 96).map (fun j => Lean.mkIntLit (fieldSum s k.getNat left j))
  Lean.Meta.mkArrayLit (Lean.mkConst ``Int) v

syntax "field_table " ident ident num ident : command

open Lean in
macro_rules
  | `(field_table $name:ident $s:ident $k:num $input:ident) => do
    let values := mkIdent (name.getId.appendAfter "_words")
    let numbers ← `(noncomputable def $values : Array ℤ := field_array $s $k:num $input)
    let proof ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : FieldTable $s $k $input := ⟨$values,by
        intro j
        fin_cases j <;> decide +kernel⟩)
    pure (Lean.mkNullNode #[numbers,proof])

end Grothendieck.Harmonic
