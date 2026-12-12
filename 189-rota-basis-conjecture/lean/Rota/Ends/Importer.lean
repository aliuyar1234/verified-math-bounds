import Rota.Ends.Schedule
import Lean

/- Build terms for the actual input conjunctions in the existing certificate.
   The numerical rule arguments have no logical status until typechecked. -/
open Lean Elab Command
namespace Rota.Ends.Importer

private def join (xs : Array (Expr × Expr)) : Expr × Expr := Id.run do
  let mut a := xs
  for _ in [0:32] do
    if a.size == 1 then return a[0]!
    let mut z := #[]
    for i in [0:a.size:2] do
      let (x,h) := a[i]!
      if i+1 == a.size then
        z := z.push (x,h)
      else
        let (y,k) := a[i+1]!
        z := z.push (mkApp2 (mkConst ``And) x y, mkApp4 (mkConst ``And.intro) x y h k)
    a := z
  return (mkConst ``True,mkConst ``True.intro)

private def inputs (f : Expr) (n i : Nat) : Expr := Id.run do
  let mut t := f
  for j in [0:n.log2+1] do
    let k := n.log2-j
    if ((i >>> (k+1)) <<< (k+1)) + (1 <<< k) < n then
      t := if (i >>> k) % 2 == 0 then t.appFn!.appArg! else t.appArg!
  return t.appArg!

private def bind (lam : Bool) (domain : Array Expr) (body : Expr) : Expr := Id.run do
  let mut e := body
  for d in domain.reverse do
    e := if lam then .lam `x d e .default else .forallE `x d e .default
  return e

private def same (ty v : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty v

private def construct (cert : Name) (first table : Nat) (rules : String) : CoreM Unit := do
  let env ← getEnv
  let ns := `Rota.Certificates ++ cert
  let nm := `Rota.Ends ++ cert
  let rows := (rules.splitOn ";").toArray
  let stage := mkConst (if first == 1 then ``Bool.true else ``Bool.false)
  let r := mkBVar 2
  let key := mkRawNatLit table
  let domain := #[mkConst ``Values,mkApp (mkConst ``Laws) (mkBVar 0),
    mkApp2 (mkConst ``Block) stage (mkBVar 1)]
  let args := #[r,mkBVar 1,mkBVar 0]
  let v := mkApp2 (mkConst ``valn) r key
  let methods := #[``monotone,``step,``square,``erase,``apart,``pivot,``noSchedule,``fixedStart,
    ``noShared,``noCross,``noEight,``properGate,``goodGate]
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)
  let mut chunks := #[]
  for j in [0:rows.size:16] do
    let idx := j/16
    let part := ns ++ Name.mkSimple s!"inputs{idx}"
    let some (.defnInfo defn) := env.find? part | throwError "absent {part}"
    let sz := min 16 (rows.size-j)
    let mut leaves := #[]
    for i in [0:sz] do
      let line := ((rows[j+i]!.splitOn " ").map String.toNat!).toArray
      let c := inputs defn.value.bindingBody! sz i
      let kind := line[0]!
      let xs := (line.extract 1 line.size).map mkRawNatLit
      let f := mkApp2 (mkConst methods[kind]!) r key
      let g := if kind < 5 then mkApp f (mkBVar 1) else if kind == 9 then
          mkApp2 f (mkBVar 0) (mkBVar 1) else if kind < 11 then mkApp f (mkBVar 0) else f
      let h := mkApp (mkAppN (mkApp g c) xs) refl
      let eq := fun i => same (mkSort .zero) (mkApp v xs[i]!)
      let term := if kind == 7 then mkApp h (eq 0) else if kind == 11 then mkApp h (eq 3)
        else if kind == 12 then mkApp2 h (eq 4) (eq 0) else h
      leaves := leaves.push (mkApp2 (mkConst ``Resolution.Holds) v c,term)
    let name := nm ++ Name.mkSimple s!"verify{idx}"
    let statement := mkApp (mkConst part) v
    addDecl (.thmDecl {name, type := bind false domain statement, value := bind true domain (join leaves).2, levelParams := []})
    chunks := chunks.push (statement,mkAppN (mkConst name) args)
  let mut groups := #[]
  for i in [0:chunks.size:128] do
    groups := groups.push (join (chunks.extract i (i+128)))
  let proof := mkApp2 (mkConst (ns ++ `refuted)) v (join groups).2
  addDecl (.thmDecl {name := nm ++ `impossible, type := bind false domain (mkConst ``False), value := bind true domain proof, levelParams := []})

elab "justifySchedule " cert:ident first:num k:num rules:str : command =>
  liftCoreM <| construct cert.getId first.getNat k.getNat rules.getString
end Rota.Ends.Importer
