import Lean
import RotaGen.Resolution

/-!
The importer builds ordinary theorem applications. It has no proof-acceptance
role. The kernel checks the types of all projections and applications, including
the conversion from a sequence of cuts to its numeral and the last empty clause.
The only declarations it emits are conjunctions of input clauses and theorems.
-/
open Lean Elab Command
namespace RotaGen

private def takeNum (b : ByteArray) (i : Nat) : Nat × Nat := Id.run do
  let mut n := 0
  for j in [0:6] do
    let x := b[i+j]!.toNat
    let z := if x > 92 then x-36 else x-35
    n := n ||| ((z % 32) <<< (5*j))
    if z < 32 then return (n,i+j+1)
  return (0,b.size)

private def valType : Expr := Expr.forallE .anonymous (mkConst ``Nat) (mkSort .zero) .default

private def holds (v c : Expr) := mkApp2 (mkConst ``Rota.Resolution.Holds) v c

private def conjoin (xs : Array Expr) : Expr := Id.run do
  let mut a := xs
  for _ in [0:32] do
    if a.size == 1 then return a[0]!
    let mut z := #[]
    for i in [0:a.size:2] do
      z := z.push (if i+1 == a.size then a[i]! else mkApp2 (mkConst ``And) a[i]! a[i+1]!)
    a := z
  return mkConst ``True

private def project (a : Expr) (n i : Nat) : Expr := Id.run do
  let mut e := a
  for j in [0:n.log2+1] do
    let k := n.log2-j
    if ((i >>> (k+1)) <<< (k+1)) + (1 <<< k) < n then
      e := .proj ``And ((i >>> k) % 2) e
  return e

private def definePart (name : Name) (xs : Array Expr) : CoreM Unit := do
  let type := Expr.forallE `v valType (mkSort .zero) .default
  let value := Expr.lam `v valType (conjoin xs) .default
  addDecl (.defnDecl {name, type, value, levelParams := [], hints := .abbrev, safety := .safe})

private def derive (name inputs : Name) (res proof : Expr) : CoreM Unit := do
  let dom := mkApp (mkConst inputs) (mkBVar 0)
  let type := Expr.forallE `v valType (.forallE `h dom res .default) .default
  let value := Expr.lam `v valType (.lam `h dom proof .default) .default
  addDecl (.thmDecl {name, type, value, levelParams := []})

private def extract (e : Expr) (n i : Nat) : Expr := Id.run do
  let mut t := e
  for j in [0:n.log2+1] do
    let k := n.log2-j
    if ((i >>> (k+1)) <<< (k+1)) + (1 <<< k) < n then
      t := if (i >>> k) % 2 == 0 then t.appFn!.appArg! else t.appArg!
  return t.appArg!

private def loadProof (ns : Name) (start stop : Nat) (b : ByteArray) : CoreM Unit := do
  let (vars, i) := takeNum b 0
  let (count, i) := takeNum b i
  let (total, i) := takeNum b i
  let mut pos := i
  let inputs := ns ++ `Inputs
  let mut masks := Array.emptyWithCapacity (count+total)
  let mut proofs := Array.emptyWithCapacity (count+total)
  let mut nums := Array.emptyWithCapacity (count+total)
  let mut parts := #[]
  let block := 16
  let v := mkBVar 1
  let h := mkBVar 0
  let nb := (count+block-1)/block
  let group := 128
  let ng := (nb+group-1)/group
  let env ← getEnv
  for t in [0:nb] do
    let name := ns ++ Name.mkSimple s!"inputs{t}"
    let getter := ns ++ Name.mkSimple s!"part{t}"
    let sz := min block (count-t*block)
    let mut sub := #[]
    let mut old := mkConst ``True
    if start != 0 then
      let some (.defnInfo d) := env.find? name | throwError "missing inputs {name}"
      old := d.value.bindingBody!
    for j in [0:sz] do
      let mut mask := 0
      if start == 0 then
        let (len, next) := takeNum b pos
        pos := next
        for _ in [0:len] do
          let (x, p) := takeNum b pos
          pos := p
          mask := mask ||| (1 <<< x)
      else
        let .lit (.natVal x) := extract old sz j | throwError "expected input numeral"
        mask := x
      masks := masks.push mask
      let c := mkRawNatLit mask
      nums := nums.push c
      sub := sub.push (holds (mkBVar 0) c)
      proofs := proofs.push (project (mkApp2 (mkConst getter) v h) sz j)
    if start == 0 then
      definePart name sub
      parts := parts.push (mkApp (mkConst name) (mkBVar 0))
  if start == 0 then
    let mut groups := #[]
    for g in [0:ng] do
      let name := ns ++ Name.mkSimple s!"group{g}"
      definePart name (parts.extract (g*group) ((g+1)*group))
      groups := groups.push (mkApp (mkConst name) (mkBVar 0))
    definePart inputs groups
    for g in [0:ng] do
      let name := ns ++ Name.mkSimple s!"group{g}"
      let getter := ns ++ Name.mkSimple s!"getGroup{g}"
      derive getter inputs (mkApp (mkConst name) v) (project h ng g)
      let sz := min group (nb-g*group)
      for j in [0:sz] do
        let t := g*group+j
        let part := ns ++ Name.mkSimple s!"part{t}"
        let ty := mkApp (mkConst (ns ++ Name.mkSimple s!"inputs{t}")) v
        derive part inputs ty (project (mkApp2 (mkConst getter) v h) sz j)
  for j in [0:start] do
    let name := ns ++ Name.mkSimple s!"line{j}"
    let some (.thmInfo d) := env.find? name | throwError "missing line {name}"
    let c := d.type.bindingBody!.bindingBody!.appArg!
    let .lit (.natVal mask) := c | throwError "expected numeral at {name}"
    masks := masks.push mask
    nums := nums.push c
    proofs := proofs.push (mkApp2 (mkConst name) v h)
  let even := ((1 <<< (2*vars+2))-1)/3
  let rule := mkApp (mkConst ``Rota.Resolution.resolve) v
  let fn := mkConst ``Rota.Resolution.cut
  for j in [start:stop] do
    let (len, p) := takeNum b pos
    let (src, p') := takeNum b p
    pos := p'
    let mut mask := masks[src]!
    let mut term := proofs[src]!
    let mut code := nums[src]!
    for _ in [1:len] do
      let (t, p'') := takeNum b pos
      pos := p''
      let y := masks[t]!
      let k := ((mask &&& (((y >>> 1) &&& even) ||| ((y &&& even) <<< 1)))).log2
      mask := (mask ^^^ (1 <<< k)) ||| (y ^^^ (1 <<< (k ^^^ 1)))
      let pivot := mkRawNatLit k
      term := mkApp5 rule code nums[t]! pivot term proofs[t]!
      code := mkApp3 fn code nums[t]! pivot
    let name := ns ++ Name.mkSimple s!"line{j}"
    let c := mkRawNatLit mask
    derive name inputs (holds v c) term
    masks := masks.push mask
    nums := nums.push c
    proofs := proofs.push (mkApp2 (mkConst name) v h)
  unless pos == b.size do throwError "unexpected input length"
  if stop == total then
    derive (ns ++ `refuted) inputs (mkConst ``False)
      (mkApp2 (mkConst ``Rota.Resolution.empty) v proofs.back!)

elab "refute " n:ident lo:num hi:num d:str : command => do
  liftCoreM <| loadProof (`Rota.Certificates ++ n.getId) lo.getNat hi.getNat d.getString.toUTF8

end RotaGen
