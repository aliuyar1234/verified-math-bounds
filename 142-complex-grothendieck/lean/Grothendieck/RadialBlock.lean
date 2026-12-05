import Grothendieck.ColumnProposal

namespace Grothendieck.Radial

def checkedWord (i m word : ℕ) : Bool :=
  fastCheckFrom longGrid (endpoint i^2) (endpoint (i+1)^2) (1024^2) m 0 (columnCount m) word
    (state longGrid ((endpoint i:ℚ)/1024) ((endpoint (i+1):ℚ)/1024) (cachedBases i) m 0)

structure ColumnBlock where
  mode : ℕ
  start : ℕ
  get : (j : Fin 8) → CertifiedColumn (start+j.val) mode

/-- Inputs to the column checker are fixed numeral proposals for the specified
eight bins. Each block's proof is replayed with the ordinary Lean kernel. -/
syntax "radial_block " ident num num : command

open Lean in
macro_rules
  | `(radial_block $name:ident $m:num $start:num) => do
    let mut cmds := #[]
    let mut get ← `(fun i => Fin.elim0 i)
    for j in [0:8] do
      let i := Syntax.mkNumLit (start.getNat+j).repr
      let id := mkIdent (name.getId.appendAfter ("_c"++toString j))
      cmds := cmds.push (← `(set_option maxHeartbeats 0 in
        set_option maxRecDepth 8192 in
        noncomputable def $id : CertifiedColumn $i $m := ⟨column_numeral $i:num $m:num, by decide +kernel⟩))
      let reversed := mkIdent (name.getId.appendAfter ("_c"++toString (7-j)))
      get ← `(Fin.cases $reversed $get)
    let finalCmd ← `(noncomputable def $name : ColumnBlock := ⟨$m,$start,$get⟩)
    pure (Lean.mkNullNode (cmds.push finalCmd))

end Grothendieck.Radial
