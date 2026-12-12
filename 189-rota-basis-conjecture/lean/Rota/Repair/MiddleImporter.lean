import Rota.Repair.Guards
import Lean

/- Build terms for the actual input conjunctions in the existing certificate.
   The numerical rule arguments have no logical status until typechecked. -/
open Lean Elab Command
namespace Rota.Fifteen.Repair.MiddleImporter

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

private def nums (xs : Array Nat) : Expr := Id.run do
  let mut l := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for a in xs.reverse do
    l := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit a) l
  return l

private def same (ty v : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty v

private def comparison (line : Array Nat) (I d w g opt v refl : Expr) : Expr := Id.run do
  let xs := line.extract 2 22
  let ys := line.extract 22 42
  let mapRefl := fun l => same (mkApp (mkConst ``List [.zero]) (mkSort .zero))
    (mkApp4 (mkConst ``List.map [.zero,.zero]) (mkConst ``Nat) (mkSort .zero) v (nums l))
  let mut h := mkAppN (mkConst ``beginCmp) #[I,d,w,g,opt,mkRawNatLit line[1]!,nums xs,nums ys,
    refl,mapRefl xs,mapRefl ys]
  let mut s := 2
  for i in [0:20] do
    let x := mkRawNatLit xs[i]!
    let y := mkRawNatLit ys[i]!
    let l := nums (xs.extract (i+1) 20)
    let r := nums (ys.extract (i+1) 20)
    let len := same (mkConst ``Nat) (mkRawNatLit (19-i))
    let lit := mkRawNatLit s
    if 42+3*i >= line.size then
      return mkAppN (mkConst ``reject) #[v,lit,x,y,l,r,h,len]
    let mode := line[42+3*i]!
    let u := line[43+3*i]!
    let t := line[44+3*i]!
    let a := mkRawNatLit u
    let b := mkRawNatLit t
    let eq := fun n => same (mkSort .zero) (mkApp v n)
    if mode == 0 then
      h := mkAppN (mkConst ``keep) #[v,lit,x,l,r,h,len]
    else if mode == 1 then
      h := mkAppN (mkConst ``setFirst) #[v,x,y,l,r,h,len,a,refl,eq a]
      s := 2*u
    else
      h := mkAppN (mkConst (if mode == 2 then ``setNext else ``setRev))
        #[v,lit,x,y,l,r,h,len,a,b,eq a,eq b]
      s := 2*t+1
  return mkConst ``True.intro

private def construct (cert tier : Name) (size iso key numExtras : Nat) (rules : String) : CoreM Unit := do
  let env ← getEnv
  let ns := `Rota.Certificates ++ cert
  let nm := `Rota.Fifteen.Repair ++ tier
  let rows := (rules.splitOn ";").toArray
  let d := mkRawNatLit size
  let mut domain := #[mkConst ``Test,mkApp2 (mkConst ``Frame) d (mkBVar 0),
    mkApp (mkConst ``Stuck) (mkBVar 1),mkApp2 (mkConst ``NoGain) d (mkBVar 2)]
  if iso == 0 then
    domain := domain.push (mkApp2 (mkConst ``NoExposure) d (mkBVar 3))
    domain := domain.push (mkApp2 (mkConst ``Optimal) d (mkBVar 4))
  domain := domain.push (mkApp (mkConst (nm ++ `Special)) (mkBVar (domain.size-1)))
  let args := (Array.range domain.size).reverse.map mkBVar
  let I := args[0]!
  let L := args[1]!
  let common := mkApp3 (mkConst ``Frame.common) d I L
  let w := mkRawNatLit key
  let g := mkApp (mkConst (nm ++ `aux)) I
  let v := mkApp3 (mkConst ``value) I w g
  let methods := #[mkApp4 (mkConst ``down) I w g common,mkApp5 (mkConst ``augment) I d w g L,
    mkApp4 (mkConst ``cover) I w g common,mkApp6 (mkConst ``full) I d w g L args[2]!,
    mkApp (mkConst ``gateL) v,mkApp (mkConst ``gateR) v,mkApp (mkConst ``gateOut) v]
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
      let term ← if kind == 8 then pure (comparison line I d w g (mkBVar 1) v refl)
        else if kind >= 9 then do
          let vals := (line.extract 1 line.size).map mkRawNatLit
          let eq := fun i => same (mkSort .zero) (mkApp v i)
          if kind == 12 then
            pure (mkApp2 (mkAppN (mkApp (mkConst ``gate5In) v) vals) refl (eq vals[0]!))
          else if kind == 13 then
            pure (mkApp (mkAppN (mkApp (mkConst ``gate5Out) v) vals) (eq vals[0]!))
          else
            let meth := if kind == 9 then ``noGain else if kind == 10 then ``noGain5 else ``noIso
            let hyp := if kind == 11 then args[4]! else args[3]!
            let h := mkApp (mkAppN (mkApp7 (mkConst meth) I d w g L hyp c) vals) refl
            pure (if kind == 10 then mkApp h (eq vals[4]!) else h)
        else if kind == 7 then do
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

elab "justifyMiddle " cert:ident tier:ident d:num iso:num k:num n:num rules:str : command =>
  liftCoreM <| construct cert.getId tier.getId d.getNat iso.getNat k.getNat n.getNat rules.getString
end Rota.Fifteen.Repair.MiddleImporter
