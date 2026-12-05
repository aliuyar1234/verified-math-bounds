import Grothendieck.UnsignedDigits

open Finset
namespace Grothendieck.Harmonic

def cachedFieldSum (s : Array ℤ) (k : ℕ) (left : Array ℤ) (indices dict : Array ℕ) (j : ℕ) : ℤ :=
  let keys := indices[j]?.getD 0
  let sg : ℤ := if (s[j]?.getD 0)<0 then -((-1)^k) else 1
  sg*sumIndices (fun i => (left[i]?.getD 0)*cachedNumber dict (readN 11 keys i)) 96

theorem cachedFieldSum_eq (s : Array ℤ) (k : ℕ) (left : Array ℤ) (c : IndexCache s) (d : ModeCache k) (j : Fin 96) :
    cachedFieldSum s k left c.words d.words j.val=fieldSum s k left j.val := by
  simp only [cachedFieldSum,fieldSum,sumIndices_eq,mul_sum]
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [c.correct i j,d.correct _ (index_bound ..)]
  unfold field
  dsimp only
  split <;> ring

syntax "index_cache " ident ident : command
syntax "mode_cache " ident num : command

open Lean in
macro_rules
  | `(index_cache $name:ident $s:ident) => do
    let words := mkIdent (name.getId.appendAfter "_words")
    let nums ← `(noncomputable def $words : Array ℕ := by_elab
      Lean.Meta.mkArrayLit (Lean.mkConst ``Nat) ((List.range 96).map (fun j => Lean.mkNatLit (indicesPiece $s j))))
    let proof ← `(set_option maxHeartbeats 0 in
      noncomputable def $name : IndexCache $s := ⟨$words,by intro j; fin_cases j <;> decide +kernel⟩)
    pure (Lean.mkNullNode #[nums,proof])
  | `(mode_cache $name:ident $k:num) => do
    let words := mkIdent (name.getId.appendAfter "_words")
    let nums ← `(noncomputable def $words : Array ℕ := by_elab
      Lean.Meta.mkArrayLit (Lean.mkConst ``Nat) ((List.range 33).map (fun j => Lean.mkNatLit (dictionaryPiece $k j))))
    let proof ← `(set_option maxHeartbeats 0 in
      noncomputable def $name : ModeCache $k := ⟨$words,by intro j; fin_cases j <;> decide +kernel⟩)
    pure (Lean.mkNullNode #[nums,proof])

elab "cached_field_numbers " s:ident k:num left:ident idx:term " using " dic:term : term => do
  let shifts ← NumeralArrays.ints s 96
  let weights ← NumeralArrays.ints left 96
  let i ← NumeralArrays.nats idx 96
  let d ← NumeralArrays.nats dic 33
  Lean.Meta.mkArrayLit (Lean.mkConst ``Int) ((List.range 96).map (fun j =>
    Lean.mkIntLit (cachedFieldSum shifts k.getNat weights i d j)))

syntax "cached_field_table " ident ident num ident ident ident : command

open Lean in
macro_rules
  | `(cached_field_table $name:ident $s:ident $k:num $left:ident $idx:ident $dic:ident) => do
    let words := mkIdent (name.getId.appendAfter "_words")
    let nums ← `(set_option maxHeartbeats 0 in
      noncomputable def $words : Array ℤ := cached_field_numbers $s $k:num $left ($idx).words using ($dic).words)
    let proof ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : FieldTable $s $k $left := ⟨$words,by
        intro j
        apply Eq.trans _ (cachedFieldSum_eq $s $k $left $idx $dic j)
        fin_cases j <;> decide +kernel⟩)
    pure (Lean.mkNullNode #[nums,proof])

end Grothendieck.Harmonic
