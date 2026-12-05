import Grothendieck.HelperCheckpoints

namespace Grothendieck.Harmonic

def HelperEncoding.positiveAsSigned {cs : Array ℚ} (p : HelperEncoding cs true)
    (h : helperTerms cs false=helperTerms cs true) : HelperEncoding cs false :=
  ⟨p.word,by rw [p.checked]; unfold fullHelperWord; rw [h]⟩

open Lean Elab Term in
elab "finish_value " row:num p:term : term => do
  let w ← storedInt (← elabTerm p (some (mkConst ``Int)))
  let i : Fin 17 := ⟨row.getNat%17,Nat.mod_lt _ (by decide)⟩
  return mkIntLit (finishHelper (rows i).helperInput w)

syntax "stored_helper " ident ident ident num term : command

open Lean in
macro_rules
  | `(stored_helper $name:ident $original:ident $point:ident $row:num $pos:term) => do
    let word := mkIdent (name.getId.appendAfter "_word")
    let nums ← `(noncomputable def $word : ℤ := finish_value $row:num ($point).word)
    let cert ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $name : HelperEncoding (rows $row).helperInput $pos :=
      ⟨$word,Eq.trans (show $word=($original).word from by decide +kernel) ($original).checked⟩)
    pure (Lean.mkNullNode #[nums,cert])

end Grothendieck.Harmonic
