module
public meta import Lean.Elab.Command
public meta import Lean.AddDecl
public meta section

/-!
The converter supplies *hints* for constructing lambda terms. This command
does no proof by evaluating a checker. Each row becomes an ordinary kernel
declaration. The hypotheses are projections from a conjunction of clauses.
A clause is curried: it takes a proof falsifying each literal and returns False.
The integer at a propagation step names the one still open literal.
-/
open Lean Elab Command

namespace CompileRUP

def word (b : ByteArray) (i : Nat) : Nat :=
  let p := 4*i
  b[p]!.toNat + 256 * (b[p+1]!.toNat + 256 * (b[p+2]!.toNat + 256 * b[p+3]!.toNat))

def arr (p q : Expr) := Expr.forallE .anonymous p q .default
def lam (p q : Expr) := Expr.lam .anonymous p q .default
def bot := mkConst ``False
def valuation := arr (mkConst ``Nat) (mkSort 0)

def denial (v : Expr) (x : Nat) : Expr :=
  let p := mkApp v (mkRawNatLit (x/2))
  if x % 2 == 0 then arr p bot else p

def formula (depth : Nat) (r : Array Nat) : Expr := Id.run do
  let mut result := bot
  for i in [:r.size] do
    let j := r.size-1-i
    result := arr (denial (mkBVar (depth+j)) r[j]!) result
  return result

def nameAt (base : Name) (i : Nat) := Name.str base ("r" ++ toString i)

def buildInputs (base : Name) (rows : Array (Array Nat)) : CoreM (Array Expr) := do
  let n := rows.size - 1
  let mut layer := (rows.extract 1 rows.size).map (formula 0)
  let mut idx := 0
  let mut levels := #[n]
  while layer.size > 1 do
    let mut next := #[]
    for j in [:(layer.size+1)/2] do
      let a := layer[2*j]!
      let body := if 2*j+1 < layer.size then mkApp2 (mkConst ``And) a layer[2*j+1]! else a
      next := next.push body
    idx := idx + 1
    levels := levels.push next.size
    if idx % 5 == 0 || next.size == 1 then
      for j in [:next.size] do
        let nm := if next.size == 1 then base ++ `Inputs else
          Name.str base ("b" ++ toString idx ++ "_" ++ toString j)
        addDecl (.defnDecl {
          name := nm, levelParams := [], type := arr valuation (mkSort 0),
          value := lam valuation next[j]!, hints := .regular 1, safety := .safe}) (forceExpose := true)
        next := next.set! j (mkApp (mkConst nm) (mkBVar 0))
    layer := next
  let mut paths := #[mkBVar 0]
  for d in [:idx] do
    let len := levels[idx-1-d]!
    let mut next := #[]
    for j in [:len] do
      let p := paths[j/2]!
      next := next.push (if j+1 == len && j%2 == 0 then p else Expr.proj ``And (j%2) p)
    paths := next
  return #[bot] ++ paths

def readRow (b : ByteArray) (pos : Nat) : Array Nat := Id.run do
  let mut row := #[]
  for j in [:word b pos] do row := row.push (word b (pos+j+1))
  return row

def header (base : Name) (file : String) : CoreM Unit := do
  let b ← IO.FS.readBinFile file
  let ns := word b 0
  if ns < 2 then throwError "expected at least two input clauses"
  let mut rows : Array (Array Nat) := #[#[]]
  let mut pos := 2
  for _ in [:ns] do
    let row := readRow b pos
    rows := rows.push row
    pos := pos + row.size+1
  let paths ← buildInputs base rows
  let hn := mkApp (mkConst (base ++ `Inputs)) (mkBVar 0)
  for i in [1:ns+1] do
    addDecl (.thmDecl {
      name := nameAt base i, levelParams := [], type := arr valuation (arr hn (formula 1 rows[i]!)),
      value := lam valuation (lam hn paths[i]!)})

def prove (base : Name) (rowId : Nat) (index : ByteArray)
    (b : ByteArray) (offset n : Nat) (goal : Array Nat) : CoreM Expr := do
  let mut ctx : Std.HashMap Nat Nat := {}
  let mut stack : Array (Expr × Expr) := #[]
  for j in [:goal.size] do ctx := ctx.insert goal[j]! j
  let mut term := bot
  for j in [:n] do
    let id := word b (offset+2*j)
    let x := word b (offset+2*j+1)
    if id == 0 || id >= rowId || (x == 0) != (j+1 == n) then
      throwError "bad reason in row {rowId}"
    let depth := goal.size + j
    let k := depth + (if x == 0 then 0 else 1)
    let v := mkBVar (k+1)
    let mut use := mkApp2 (mkConst (nameAt base id)) v (mkBVar k)
    let here := word index id
    for i in [:word b here] do
      let t := word b (here+i+1)
      if t == x then use := mkApp use (mkBVar 0)
      else
        let some pos := ctx[t]? | throwError "missing literal {t} in row {rowId}"
        use := mkApp use (mkBVar (k-1-pos))
    if x == 0 then term := use
    else
      let u := mkBVar (depth+1)
      let h := lam (denial u x) use
      let z := x ^^^ 1
      let type := denial u z
      let proof := if x % 2 == 0 then mkApp2 (mkConst ``Classical.byContradiction) type h else h
      stack := stack.push (type, proof)
      ctx := ctx.insert z depth
  for e in stack.reverse do term := .letE .anonymous e.1 e.2 term true
  for j in [:goal.size] do
    let i := goal.size-1-j
    term := lam (denial (mkBVar (i+1)) goal[i]!) term
  return term

def shard (base : Name) (file : String) (start stop : Nat) : CoreM Unit := do
  let b ← IO.FS.readBinFile file
  let index ← IO.FS.readBinFile (file ++ ".idx")
  let ns := word b 0
  let nl := word b 1
  if stop > nl || start >= stop then throwError "invalid bounds"
  for i in [ns+start+1:ns+stop+1] do
    let pos := word index i
    let row := readRow b pos
    let pos := pos+1+row.size
    let n := word b pos
    if n == 0 then throwError "empty reason list"
    let val ← prove base i index b (pos+1) n row
    let hn := mkApp (mkConst (base ++ `Inputs)) (mkBVar 0)
    let name := if i == ns+nl then base ++ `unsat else nameAt base i
    if i == ns+nl && !row.isEmpty then throwError "missing contradiction"
    addDecl (.thmDecl {
      name, levelParams := [], type := arr valuation (arr hn (formula 1 row)),
      value := lam valuation (lam hn val)})

end CompileRUP
