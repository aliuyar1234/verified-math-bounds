import Grothendieck.CachedFields

open Finset
namespace Grothendieck.Harmonic

def listFieldDot (dict : Array ℕ) (keys : ℕ) : List ℤ → ℕ → ℤ
  | [],_ => 0
  | x::xs,i => x*cachedNumber dict (readN 11 keys i)+listFieldDot dict keys xs (i+1)

private theorem listFieldDot_ofFn (dict : Array ℕ) (keys n : ℕ) (w : Fin n → ℤ) (start : ℕ) :
    listFieldDot dict keys (List.ofFn w) start=∑ i, w i*cachedNumber dict (readN 11 keys (start+i.val)) := by
  induction n generalizing start with
  | zero => simp [listFieldDot]
  | succ n ih =>
    rw [List.ofFn_succ,listFieldDot,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    simp only [Nat.add_comm 1,Nat.add_assoc]

private theorem tableList {α : Type} (a : Array α) (z : α) {n : ℕ} (h : a.size=n) :
    a.toList=List.ofFn (fun j : Fin n => a[j.val]?.getD z) := by
  subst n
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp

def listFieldSum (s : Array ℤ) (k : ℕ) (left : Array ℤ) (idx dict : Array ℕ) (j : ℕ) :=
  let sg : ℤ := if (s[j]?.getD 0)<0 then -((-1)^k) else 1
  sg*listFieldDot dict (idx[j]?.getD 0) left.toList 0

theorem listFieldSum_eq (s : Array ℤ) (k : ℕ) (left : Array ℤ) (idx dict : Array ℕ) (j : ℕ)
    (hl : left.size=96) : listFieldSum s k left idx dict j=cachedFieldSum s k left idx dict j := by
  have he := tableList left 0 hl
  rw [listFieldSum,cachedFieldSum,he,listFieldDot_ofFn,sumIndices_eq,← Fin.sum_univ_eq_sum_range]
  simp only [Nat.zero_add]

syntax "list_field_table " ident ident num ident ident ident : command

open Lean in
macro_rules
  | `(list_field_table $name:ident $s:ident $k:num $left:ident $idx:ident $dic:ident) => do
    let words := mkIdent (name.getId.appendAfter "_words")
    let nums ← `(set_option maxHeartbeats 0 in
      noncomputable def $words : Array ℤ := cached_field_numbers $s $k:num $left ($idx).words using ($dic).words)
    let proof ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : FieldTable $s $k $left := ⟨$words,by
        intro j
        apply Eq.trans _ ((listFieldSum_eq $s $k $left ($idx).words ($dic).words j (by decide)).trans
          (cachedFieldSum_eq $s $k $left $idx $dic j))
        fin_cases j <;> decide +kernel⟩)
    pure (Lean.mkNullNode #[nums,proof])

end Grothendieck.Harmonic
