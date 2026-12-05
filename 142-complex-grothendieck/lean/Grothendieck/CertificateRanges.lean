import Grothendieck.ColumnAggregation

namespace Grothendieck.Harmonic

/-- Check consecutive closed numeric statements and join the resulting intervals. -/
syntax "checked_interval " ident num num term : command

open Lean in
macro_rules
  | `(checked_interval $name:ident $start:num $size:num $pred:term) => do
    let mut cmds := #[]
    let mut pieces := #[]
    for j in [0:(size.getNat+15)/16] do
      let g := mkIdent (name.getId.appendAfter ("_g"++toString j))
      let base := Syntax.mkNumLit (start.getNat+16*j).repr
      let count := Syntax.mkNumLit (min 16 (size.getNat-16*j)).repr
      cmds := cmds.push (← `(set_option maxHeartbeats 0 in
        set_option maxRecDepth 8192 in
        private theorem $g : Checks $pred $base $count := by
          intro i
          fin_cases i <;> decide +kernel))
      pieces := pieces.push g
    let some last := pieces.back? | Macro.throwError "expected a nonempty interval"
    let mut joined ← `($last)
    for p in pieces.pop.reverse do
      joined ← `(Checks.append $p $joined)
    let out ← `(theorem $name : Checks $pred $start $size := $joined)
    pure (Lean.mkNullNode (cmds.push out))

end Grothendieck.Harmonic
