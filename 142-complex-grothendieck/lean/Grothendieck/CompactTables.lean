import Grothendieck.CompactCoefficients
import Grothendieck.ColumnAggregation

namespace Grothendieck.Harmonic

open Lean Elab Term Meta in
elab "compact_numbers " n:num v:term : term => do
  let e ← elabTerm v (some (mkConst ``DigitVector))
  let readNat (name : Name) : TermElabM Nat := do
    let some r ← getNatValue? (← withTransparency .all (whnf (mkApp (mkConst name) e))) | throwError "expected a stored scale"
    return r
  let bits ← readNat ``DigitVector.bits
  let den ← readNat ``DigitVector.denominator
  let w ← withTransparency .all (storedInt (mkApp (mkConst ``DigitVector.word) e))
  let vector : DigitVector := ⟨bits,den,w⟩
  let ticks := (List.range n.getNat).map (fun i => mkIntLit (vector.tick (2*i+1)))
  mkArrayLit (mkConst ``Int) ticks

syntax "compact_vector " ident num term : command

open Lean in
macro_rules
  | `(compact_vector $name:ident $count:num $v:term) => do
    let words := mkIdent (name.getId.appendAfter "_ticks")
    let numbers ← `(set_option exponentiation.threshold 1048576 in
      set_option maxHeartbeats 0 in
      set_option maxRecDepth 8192 in
      noncomputable def $words : Array ℤ := compact_numbers $count:num $v)
    let mut cmds := #[numbers]
    let mut names := #[]
    for b in [0:(count.getNat+15)/16] do
      let g := mkIdent (name.getId.appendAfter ("_g"++toString b))
      let start := Syntax.mkNumLit (b*16).repr
      let size := Syntax.mkNumLit (min 16 (count.getNat-b*16)).repr
      cmds := cmds.push (← `(set_option maxHeartbeats 0 in
        set_option maxRecDepth 8192 in
        theorem $g : Checks (fun i => ($words)[i]?.getD 0=($v).tick (2*i+1)) $start $size := by
          intro i
          fin_cases i <;> decide +kernel))
      names := names.push g
    let some last := names.back? | Macro.throwError "expected nonempty coefficient set"
    let mut all ← `($last)
    for id in names.pop.reverse do
      all ← `(Checks.append $id $all)
    let output ← `(noncomputable def $name : CompactVector $v $count := ⟨$words,by
      have hh : Checks (fun i => ($words)[i]?.getD 0=($v).tick (2*i+1)) 0 $count := $all
      intro i
      simpa only [Nat.zero_add] using hh i⟩)
    pure (Lean.mkNullNode (cmds.push output))

end Grothendieck.Harmonic
