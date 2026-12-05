import Grothendieck.BankColumns
import Grothendieck.StoredInteger

namespace Grothendieck.Harmonic

def Checks (P : ℕ → Prop) (start size : ℕ) := ∀ j : Fin size,P (start+j.val)

theorem Checks.append {P : ℕ → Prop} {start a b : ℕ} (x : Checks P start a) (y : Checks P (start+a) b) :
    Checks P start (a+b) := by
  intro j
  have := j.isLt
  by_cases h : j.val<a
  · exact x ⟨j.val,h⟩
  · have hh := y ⟨j.val-a,by omega⟩
    simpa only [show start+a+(j.val-a)=start+j.val by omega] using hh

open Lean Elab Term in
elab "bank_column_numbers " data:ident count:num : term => do
  let e ← elabTerm data none
  let mut result := #[]
  for E in [0:count.getNat] do
    let mut total : Int := 0
    for k in [0:97] do
      let m := (k-48)+(48-k)
      let h := (k-49)+(49-k)
      if h≤E && (E-h)%2==0 then
        let v := (E-h)/2
        let word ← storedInt (mkApp3 (mkConst ``fetchMode) e (mkNatLit k) (mkNatLit v))
        total := total+(word <<< (200*(m/2)))
    result := result.push (mkIntLit total)
  Lean.Meta.mkArrayLit (mkConst ``Int) result.toList

syntax "bank_columns " ident num ident : command

open Lean in
macro_rules
  | `(bank_columns $name:ident $cut:num $raw:ident) => do
    let count := 2*cut.getNat
    let n := Syntax.mkNumLit count.repr
    let words := mkIdent (name.getId.appendAfter "_words")
    let numbers ← `(set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $words : Array ℤ := bank_column_numbers $raw $n:num)
    let mut cmds := #[numbers]
    let mut names := #[]
    for j in [0:(count+15)/16] do
      let id := mkIdent (name.getId.appendAfter ("_g"++toString j))
      let start := Syntax.mkNumLit (16*j).repr
      let size := Syntax.mkNumLit (min 16 (count-16*j)).repr
      cmds := cmds.push (← `(set_option maxHeartbeats 0 in
        set_option maxRecDepth 8192 in
        theorem $id : Checks (fun e => ($words)[e]?.getD 0=bankColumn $raw e) $start $size := by
          intro i
          fin_cases i <;> decide +kernel))
      names := names.push id
    let some last := names.back? | Macro.throwError "expected a positive cutoff"
    let mut complete ← `($last)
    for i in names.pop.reverse do
      complete ← `(Checks.append $i $complete)
    let lastCmd ← `(theorem $name (e : ℕ) (he : e<$n) : ($words)[e]?.getD 0=bankColumn $raw e := by
      have hh : Checks (fun e => ($words)[e]?.getD 0=bankColumn $raw e) 0 $n := $complete
      simpa only [Nat.zero_add] using hh ⟨e,he⟩)
    pure (Lean.mkNullNode (cmds.push lastCmd))

end Grothendieck.Harmonic
