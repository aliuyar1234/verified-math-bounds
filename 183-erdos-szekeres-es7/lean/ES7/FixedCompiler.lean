import ES7.FixedRules
import ES7.Missing
import ES7.Compiler

/-! Compact proof generation for the fixed selections, contacts and terminal board. The rule vocabulary
consists of lemmas from the geometric modules. Every generated proof is typechecked
against the actual conjunction used by the propagation proof. -/
namespace ES7.Fixed
def branch (index cut : Nat) (left right : Prop) : Prop :=
  match Nat.ble index cut with
  | true => left
  | false => right
end ES7.Fixed

namespace CompileRUP
open Lean
def checkedGuard := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)

/-- Parameters for the geometric rules selected by a certificate. -/
def signature (m : Nat) : Name × Array Expr :=
  if m == 0 then (`ES7.Board, #[])
  else if m < 100 then (`ES7.Fixed, #[mkRawNatLit m])
  else (`ES7.Contact, #[mkConst (if m < 200 then ``false else ``true), mkRawNatLit (m%100)])

def phrase (m : Nat) (d : Expr) (s : String) : CoreM Expr := do
  let mut stack : List Expr := []
  for t in s.splitOn " " do
    match t, stack with
    | "yes", _ => stack := mkConst ``True :: stack
    | "@0", _ => stack := mkBVar 0 :: stack
    | "*", x :: f :: rest => stack := mkApp f x :: rest
    | "!", f :: rest => stack := mkApp f checkedGuard :: rest
    | "Y", f :: rest => stack := mkApp f (mkConst ``true) :: rest
    | "N", f :: rest => stack := mkApp f (mkConst ``false) :: rest
    | _, _ =>
      if t.startsWith "@" then
        stack := mkBVar ((t.drop 1).toString.toNat?.getD 0) :: stack
      else if let some n := t.toNat? then
        let f :: rest := stack | throwError "expected function"
        stack := mkApp f (mkRawNatLit n) :: rest
      else
        let (ns, params) := signature m
        let f := mkAppN (mkConst (.str ns t)) params
        stack := mkApp f d :: stack
  let [e] := stack | throwError "ill-formed proof {s}"
  return e

def interp (base : Name) (m : Nat) (atoms : Array String) : CoreM Unit := do
  let (ns, params) := signature m
  let dom := mkAppN (mkConst ns) params
  let nat := mkConst ``Nat
  let mut parts := #[mkConst ``False]
  for s in atoms do parts := parts.push (← phrase m (mkBVar 1) s)
  let mut width := 1
  while parts.size > 1 do
    let mut next := #[]
    for j in [:(parts.size+1)/2] do
      let mut body := parts[2*j]!
      if 2*j+1 < parts.size then
        body := mkApp4 (mkConst ``ES7.Fixed.branch) (mkBVar 0)
          (mkRawNatLit ((2*j+1)*width-1)) body parts[2*j+1]!
      if width == 16 || width == 512 || parts.size ≤ 2 then
        let name := if parts.size ≤ 2 then base ++ `meaning else
          Name.str base ("select" ++ toString width ++ "_" ++ toString j)
        addDecl (.defnDecl {
          name,levelParams := [],type := arr dom valuation,value := lam dom (lam nat body),
          hints := .regular width.toUInt32,safety := .safe})
        body := mkApp2 (mkConst name) (mkBVar 1) (mkBVar 0)
      next := next.push body
    width := width*2
    parts := next

def proveSources (base : Name) (m : Nat) (file : String) : CoreM Unit := do
  let [names,steps] := (← IO.FS.readFile (file ++ ".terms")).splitOn "\n--\n"
    | throwError "expected keys and clauses"
  let instr := (steps.trimAscii.toString.splitOn "\n").toArray
  interp base m (names.splitOn "\n").toArray
  let bytes ← IO.FS.readBinFile (file ++ ".bin")
  let n := word bytes 0
  if n != instr.size then throwError "mismatched plan"
  let (ns, params) := signature m
  let dom := mkAppN (mkConst ns) params
  let val := mkConst (base ++ `meaning)
  let mut pos := 2
  let mut proofs := #[]
  for i in [:n] do
    let row := readRow bytes pos
    pos := pos + row.size+1
    let mut step ← phrase m (mkBVar row.size) instr[i]!
    for k in [:row.size] do
      let j := row.size-1-k
      step := lam (denial (mkApp val (mkBVar j)) row[j]!) step
    proofs := proofs.push step
  let mut idx := 0
  let mut types := #[]
  pos := 2
  for _ in [:n] do
    let r := readRow bytes pos
    pos := pos+1+r.size
    types := types.push ((formula 0 r).instantiate1 (mkApp val (mkBVar 0)))
  while proofs.size > 1 do
    idx := idx+1
    let mut next := #[]
    let mut nextTypes := #[]
    for j in [:(proofs.size+1)/2] do
      let mut t := types[2*j]!
      let mut p := proofs[2*j]!
      if 2*j+1 < proofs.size then
        let b := types[2*j+1]!
        p := mkApp4 (mkConst ``And.intro) t b p proofs[2*j+1]!
        t := mkApp2 (mkConst ``And) t b
      if idx%5 == 0 || proofs.size ≤ 2 then
        let node := if proofs.size ≤ 2 then base ++ `Inputs else
          Name.str base ("b" ++ toString idx ++ "_" ++ toString j)
        let name := if proofs.size ≤ 2 then base ++ `satisfies else
          Name.str base ("sat" ++ toString idx ++ "_" ++ toString j)
        t := mkApp (mkConst node) (mkApp val (mkBVar 0))
        try
          addDecl (.thmDecl {name,levelParams := [],type := arr dom t,value := lam dom p})
        catch err =>
          throwError "Source group {name} failed: {err.toMessageData}"
        p := mkApp (mkConst name) (mkBVar 0)
      next := next.push p
      nextTypes := nextTypes.push t
    proofs := next
    types := nextTypes

end CompileRUP
