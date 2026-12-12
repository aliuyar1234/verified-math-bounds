import Rota.Mix.Rules
import Lean

namespace Rota.Residual.Mix
open Resolution Fifteen Fifteen.Repair Set

variable {w : Nat} (m : Model w) (key : Nat) (g : Test)

def moved (u : Nat) (x : Choice) : Choice :=
  let a := move u 0 x.2.1
  let b := move u 1 x.2.2
  if u.testBit 45 then (slotMap u x.1,b,a) else (slotMap u x.1,a,b)

def queried (x : Choice) := 2 ≤ rank (m.slot x.1.val) (mixed x.2.1 x.2.2)

theorem readQuery (x : Choice) : queried m x = flag m.Q m.l x :=
  propext (m.pair_flag x.1 x.2.1 x.2.2)

theorem moveQuery (u : Nat) (h : invertible u) (x : Choice) :
    queried m (moved u x) = flag m.Q (m.l.thenOn (labels u h)) x := by
  rw [readQuery]
  change flag m.Q m.l (moved u x) = (m.Q (m.l.slot (slotMap u x.1))).Indep
    {m.l.act (move u 0 x.2.1,flipRow u 0),m.l.act (move u 1 x.2.2,flipRow u 1)}
  by_cases test : u.testBit 45 = true
  · rw [pair_comm]; simp [moved,flag,flipRow,test]
  simp [moved,flag,flipRow,test]

theorem beginOrder (u : Nat) (xs ys : List Nat)
    (test : invertible u && follows (read w) (read w) u)
    (orig : xs.map (valuation m key g) = (markedPairs w).map (queried m))
    (other : ys.map (valuation m key g) = (markedPairs w).map (fun x => queried m (moved u x))) :
    Cmp (valuation m key g) 2 xs ys := by
  obtain ⟨hu,act⟩ := andB test
  intro _
  rw [orig,other]
  have a : queried m = flag m.Q m.l := funext (readQuery m)
  have b : (fun x => queried m (moved u x)) = flag m.Q (m.l.thenOn (labels u hu)) :=
    funext (moveQuery m u hu)
  rw [b,a]
  exact m.opt.compare hu act

end Rota.Residual.Mix


/- Build terms for the actual input conjunctions in the existing certificate.
   The numerical rule arguments have no logical status until typechecked. -/
open Lean Elab Command
namespace Rota.Residual.Mix.Importer
open Fifteen Fifteen.Repair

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

private def comparison (line : Array Nat) (w m key g v refl : Expr) : Expr := Id.run do
  let xs := line.extract 2 22
  let ys := line.extract 22 42
  let mapRefl := fun l => same (mkApp (mkConst ``List [.zero]) (mkSort .zero))
    (mkApp4 (mkConst ``List.map [.zero,.zero]) (mkConst ``Nat) (mkSort .zero) v (nums l))
  let mut h := mkAppN (mkConst ``beginOrder) #[w,m,key,g,mkRawNatLit line[1]!,nums xs,nums ys,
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

private def construct (cert : Name) (pattern table : Nat) (rules : String) : CoreM Unit := do
  let env ← getEnv
  let ns := `Rota.Certificates ++ cert
  let nm := `Rota.Residual.Mix ++ cert
  let rows := (rules.splitOn ";").toArray
  let w := mkRawNatLit pattern
  let m := mkBVar 0
  let key := mkRawNatLit table
  let domain := #[mkApp (mkConst ``Model) w]
  let args := #[m]
  let g := mkApp (mkConst (nm ++ `aux)) m
  let v := mkApp4 (mkConst ``valuation) w m key g
  let methods := #[``Mix.down,``Mix.augment,``advanceState,``rise,``Mix.capacity,``transfer,``grow,``expand]
  let gates := #[``gateL,``gateR,``gateOut]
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
      let term := if kind < 8 then
          let meth := mkApp5 (mkConst methods[kind]!) w m key g c
          mkApp (mkAppN meth xs) refl
        else if kind == 8 then comparison line w m key g v refl
        else if kind == 11 then
          mkApp3 (mkConst ``Nine.yes) v (mkRawNatLit 1) (mkConst ``True.intro)
        else
          let eq := same (mkSort .zero) (mkApp v xs[0]!)
          let index := if kind == 12 then 2 else kind-9
          mkApp (mkAppN (mkApp (mkConst gates[index]!) v) xs) eq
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

elab "justifyResidual " cert:ident pattern:num k:num rules:str : command =>
  liftCoreM <| construct cert.getId pattern.getNat k.getNat rules.getString
end Rota.Residual.Mix.Importer
