import Rota.Nine
import Lean

/- The order of rules is suggested by the translator. Each leaf of the input
   conjunction has to agree definitionally with its semantic proof. -/
open Lean Elab Command
namespace Rota.Nine.Importer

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

private def construct (n : Name) (key : Nat) (rules : String) : CoreM Unit := do
  let env ← getEnv
  let ns := `Rota.Certificates ++ n
  let nm := `Rota.Nine ++ n
  let planes := n == `ThreePlanes
  let rows := (rules.splitOn ";").toArray
  let mut domain := #[Expr.forallE .anonymous (mkConst ``Nat) (mkConst ``Nat) .default,
    mkApp (mkConst ``Laws) (mkBVar 0)]
  if planes then domain := domain.push (mkApp (mkConst ``Deletions) (mkBVar 1))
  domain := domain.push (mkApp (mkConst (if planes then ``Distinct else ``Pivots)) (mkBVar (domain.size-1)))
  domain := domain.push (mkApp (mkConst (if planes then ``BadPlanes else ``BadSquare)) (mkBVar (domain.size-1)))
  let r := mkBVar (domain.size-1)
  let L := mkBVar (domain.size-2)
  let w := mkRawNatLit key
  let v := mkApp2 (mkConst ``valn) r w
  let args := (Array.range domain.size).reverse.map mkBVar
  let methods := #[mkApp3 (mkConst ``monotone) r w L, mkApp3 (mkConst ``grow) r w L,
    mkApp3 (mkConst ``square) r w L, mkApp3 (mkConst ``pivot) r w (mkBVar 1),
    mkApp3 (mkConst ``distinct) r w (mkBVar 1), mkApp4 (mkConst ``reject) r w L (mkBVar 0),
    mkApp4 (mkConst ``rejectPlanes) r w L (mkBVar 0), mkApp4 (mkConst ``erase) r w L (mkBVar 2)]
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
      let method := methods[line[0]!]!
      let term := mkApp (mkAppN method ((line.extract 1 line.size).map mkRawNatLit)) refl
      let c := inputs d.value.bindingBody! sz i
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

elab "justifyNine " n:ident k:num rules:str : command =>
  liftCoreM <| construct n.getId k.getNat rules.getString
end Rota.Nine.Importer
