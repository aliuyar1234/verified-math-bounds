import Mathlib.Data.Rat.Cast.Order

namespace Polya.Bernstein

abbrev Vec := Array Int
abbrev Terms := List (Nat × Int)

/-- Sparse symmetric matrix entry in independent moment coordinates.
The coefficient of an off-diagonal entry includes the factor two. -/
structure Entry where
  row : Nat
  col : Nat
  terms : Terms
deriving Inhabited

structure Gram where
  size : Nat
  entries : Array Entry
deriving Inhabited

/-- Two base-10⁹ scales occur because each test is a sum of vector squares. -/
def unit : Nat := 10^9
def den : Nat := unit^2
def zero (n : Nat) : Vec := Array.replicate n 0

def linear (a : Int) (x : Vec) (b : Int) (y : Vec) : Vec :=
  Array.zipWith (fun v w => a*v+b*w) x y

def addTerms (v : Vec) (scale : Int) (xs : Terms) : Vec :=
  xs.foldl (fun out t => out.modify t.1 (fun k => k+scale*t.2)) v

/-- Each rank-one vector is encoded as unsigned 64-bit zigzag coordinates,
least significant coordinate first. Every encoding defines a valid vector. -/
def unpackVector (size word : Nat) : Vec := Id.run do
  let mut w := word
  let mut v := #[]
  for _ in [:size] do
    let x := w % (2^64)
    let z : Int := if x % 2 = 0 then (x/2 : Nat) else -((x/2+1 : Nat):Int)
    v := v.push z
    w := w / (2^64)
  return v

def contract (model : Gram) (words : Array Nat) (v : Vec) : Vec :=
  let factors := words.map (unpackVector model.size)
  model.entries.foldl (fun out t =>
    let k := factors.foldl (fun h w => h+w[t.row]! * w[t.col]!) 0
    addTerms out k t.terms) v

structure Link where
  degree : Nat
  localForm : Terms
  globalForm : Terms
  multiplier : Int
deriving Inhabited

structure Modal where
  scale : Nat
  rows : Array Terms
  positive : Array Bool
  massIndex : Nat
  hasConstant : Bool
  constantIndex : Nat
deriving Inhabited

structure Model where
  low : Array Gram
  specialBase : Array Gram
  specialSlope : Array Gram
  globalTests : Array Gram
  links : Array Link
  loc : Modal
  glob : Modal
deriving Inhabited

/-- Support of the homogeneous part after the exact integer basis change;
the fixed coordinate is returned separately. -/
def support (m : Modal) (v : Vec) : Int × Int := Id.run do
  let mut w := zero m.rows.size
  for i in [:m.rows.size] do
    w := addTerms w v[i]! m.rows[i]!
  let mut total := 0
  let mut cash := 0
  for i in [:w.size] do
    let x := w[i]!
    if m.hasConstant && i == m.constantIndex then cash := x
    else if i == m.massIndex then total := total+x
    else if m.positive[i]! then total := total+max 0 x
    else total := total+x.natAbs
  return (cash,total)

def globalResidual (m : Model) (f : Array (Array Nat)) : Int × Int := Id.run do
  let mut v := (zero m.glob.rows.size).set! m.glob.massIndex (den:Int)
  for link in m.links do
    v := addTerms v (-link.multiplier) link.globalForm
  for i in [:m.globalTests.size] do
    v := contract m.globalTests[i]! f[i]! v
  return support m.glob v

def orders (m : Model) : Array Vec :=
  m.links.foldl (fun (v : Array Vec) l =>
    v.modify l.degree (fun a => addTerms a l.multiplier l.localForm))
    (Array.replicate 3 (zero m.loc.rows.size))

structure Geometry where
  /-- All coefficients of 1, r and r² share this positive denominator. -/
  scale : Nat
  powers : Array (Array Int)
  leftScaled : Int
  rightScaled : Int
  inside : Bool
deriving Inhabited

structure LocalResult where
  /-- Unmodified homogeneous supports of the three Bernstein bins. -/
  direct : Array Int
  /-- Constant and homogeneous support after adding the positive tests. -/
  bounds : Array (Int × Int)
deriving Inhabited, DecidableEq

def shellResidual (m : Model) (ord : Array Vec) (g : Geometry)
    (f : Array (Array Nat)) : LocalResult := Id.run do
  let len := m.loc.rows.size
  let mut base := #[]
  let mut direct := #[]
  let mut off := 0
  for j in [:3] do
    let mut a := zero len
    for p in [:3] do a := linear 1 a g.powers[j]![p]! ord[p]!
    direct := direct.push (support m.loc a).2
    let mut v := zero len
    for mat in m.low do
      v := contract mat f[off]! v
      off := off+1
    base := base.push (linear 1 a g.scale v)
  if g.inside then
    for t in [:2] do
      for k in [:m.specialBase.size] do
        let a := contract m.specialBase[k]! f[off]! (zero len)
        let s := contract m.specialSlope[k]! f[off]! (zero len)
        off := off+1
        let left := linear (g.scale:Int) a g.leftScaled s
        let right := linear (g.scale:Int) a g.rightScaled s
        base := base.modify t (fun v =>
          linear 1 v 1 (if t == 0 then left else left.map (· / 2)))
        base := base.modify (t+1) (fun v =>
          linear 1 v 1 (if t == 0 then right.map (· / 2) else right))
  return ⟨direct,base.map (support m.loc)⟩

end Polya.Bernstein
