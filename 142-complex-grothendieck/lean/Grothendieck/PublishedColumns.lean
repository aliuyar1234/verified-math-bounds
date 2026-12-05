import Grothendieck.ColumnAggregation

namespace Grothendieck.Harmonic

/-- Proposals for energy digits. Each unsigned cell occupies thirteen bytes.
The spectral banks verify the columns with integer equalities. -/
private def proposedCell (bytes : ByteArray) (start : ℕ) : ℕ := Id.run do
  let mut v := 0
  for i in [0:13] do
    v := (v <<< 8)+bytes[start+12-i]!.toNat
  return v

private def proposedWord (bytes : ByteArray) (start : ℕ) (size : ℕ) : ℕ :=
  if size<2 then
    if size=0 then 0 else proposedCell bytes start
  else
    let l := size/2
    let a := proposedWord bytes start l
    let b := proposedWord bytes (start+13*l) (size-l)
    a+(b <<< (200*l))
termination_by size

open Lean Elab Term in
elab "proposed_energy " file:str cut:num : term => do
  let source ← IO.FS.realPath (← getFileName)
  let path := (((source.parent.getD source).parent.getD source).parent.getD source) / ".." / "certificates" / file.getString
  let path := path.normalize
  let bytes ← IO.FS.readBinFile path
  let count := cut.getNat
  unless bytes.size==13*count*(count+1) do throwError "incorrect energy table length"
  let mut values := #[]
  let mut start := 0
  for e in [0:2*count] do
    let size := count-e/2
    values := values.push (mkIntLit (proposedWord bytes start size))
    start := start+13*size
  Lean.Meta.mkArrayLit (mkConst ``Int) values.toList

syntax "check_energy_columns " ident num ident ident : command

open Lean in
macro_rules
  | `(check_energy_columns $name:ident $cut:num $raw:ident $words:ident) => do
    let count := 2*cut.getNat
    let n := Syntax.mkNumLit count.repr
    let mut cmds := #[]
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
    let out ← `(theorem $name (e : ℕ) (he : e<$n) : ($words)[e]?.getD 0=bankColumn $raw e := by
      have hh : Checks (fun e => ($words)[e]?.getD 0=bankColumn $raw e) 0 $n := $complete
      simpa only [Nat.zero_add] using hh ⟨e,he⟩)
    pure (Lean.mkNullNode (cmds.push out))

end Grothendieck.Harmonic
