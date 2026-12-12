import Rota.TwoGates
import Lean

/- Build terms for the actual input conjunctions in the existing certificate.
   The numerical rule arguments have no logical status until typechecked. -/
open Lean Elab Command
namespace Rota.Fifteen.Two.Importer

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

private def construct (key numExtras : Nat) (rules : String) : CoreM Unit := do
  let env ← getEnv
  let ns := `Rota.Certificates.TwoDefects
  let nm := `Rota.Fifteen.Two
  let rows := (rules.splitOn ";").toArray
  let domain := #[mkConst ``Test,mkApp (mkConst ``Laws) (mkBVar 0),
    mkApp (mkConst ``Blocked) (mkBVar 1),mkApp (mkConst ``Special) (mkBVar 2)]
  let args := (Array.range domain.size).reverse.map mkBVar
  let I := mkBVar 3
  let L := mkBVar 2
  let w := mkRawNatLit key
  let g := mkApp (mkConst ``aux) I
  let v := mkApp3 (mkConst ``value) I w g
  let methods := #[mkApp4 (mkConst ``down) I w g L,mkApp4 (mkConst ``up) I w g L,
    mkApp4 (mkConst ``cover) I w g L,mkApp5 (mkConst ``block) I w g L (mkBVar 1),
    mkApp (mkConst ``gateL) v,mkApp (mkConst ``gateR) v,mkApp (mkConst ``gateOut) v]
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)
  let mut chunks := #[]
  for j in [0:rows.size:16] do
    let idx := j/16
    let part := ns ++ Name.mkSimple s!"inputs{idx}"
    let some (.defnInfo d) := env.find? part | throwError "absent {part}"
    let sz := min 16 (rows.size-j)
    let mut leaves := #[]
    for i in [0:sz] do
      let line := ((rows[j+i]!.splitOn " ").map String.toNat!).toArray
      let c := inputs d.value.bindingBody! sz i
      let kind := line[0]!
      let term ← if kind == 7 then do
          let k := line[1]!
          let mut e := mkBVar 0
          for _ in [0:k] do e := .proj ``And 1 e
          if k+1 < numExtras then e := .proj ``And 0 e
          let mut l := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
          for a in (line.extract 2 line.size).reverse do
            l := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit a) l
          pure (mkApp3 (mkConst ``clause) v l e)
        else do
          let mut xs := (line.extract 1 line.size).map mkRawNatLit
          if kind == 2 then xs := (#[xs[0]!,c] ++ xs.extract 1 xs.size)
          let eq := if kind < 4 then refl else
            mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkSort .zero) (mkApp v xs[0]!)
          pure (mkApp (mkAppN methods[kind]! xs) eq)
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

elab "justifyTwo " k:num n:num rules:str : command =>
  liftCoreM <| construct k.getNat n.getNat rules.getString
end Rota.Fifteen.Two.Importer
