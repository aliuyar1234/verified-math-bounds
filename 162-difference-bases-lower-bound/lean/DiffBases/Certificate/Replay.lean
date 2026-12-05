import Init.Data.Nat.Sqrt.Basic

namespace DiffBases.Certificate

def unit : Int := 100000000000000
def mul (a b : Int) := a*b/unit
def mulUp (a b : Int) := -((-a*b)/unit)
def div (a b : Int) := a*unit/b
def divUp (a b : Int) := -((-a*unit)/b)
def sqrtUp (a : Int) : Int := (Nat.sqrt (a*unit).toNat : Int)+1

structure Cap where
  upper : Int
  curve : Int

structure Overlap where
  upper : Int
  atZero : Int
  curve : Int

structure Slope where
  radius : Int
  value : Int

/-- Fixed outward-rounded parameters for one angular branch. -/
structure Inputs where
  factor : Int
  radius : Int
  mass : Int
  residual : Int
  target : Int
  deficit : Int
  upper : Int
  extra : Int
  curvature : Int
  extraCurve : Int
  angle : Int
  seedLow : Int
  localCaps : List Cap
  overlap : List Overlap
  slopes : List Slope

def dist (i : Inputs) (x : Int) : Int :=
  let z := mul i.angle x
  let v := mul z z
  let w := mulUp z z
  let w2 := mulUp w w
  v/2 - divUp w2 (24*unit) + mul (mul v v) v/720 - divUp (mulUp w2 w2) (40320*unit)

def moment (i : Inputs) (x : Int) : Int :=
  let r := 2*x
  divUp (mulUp (16*i.mass) (mulUp (mulUp x x) x)) (3*unit) +
    divUp (mulUp (mulUp r r) i.deficit) (dist i r)

def massCap (u k v : Int) : Int := (u+sqrtUp (mulUp u u + mulUp (2*k) v)+1)/2

def arc (i : Inputs) (x : Int) : Int := Id.run do
  if 2*x ≥ 398*unit/1000 then return unit
  let v := moment i x
  let a := min unit (min (massCap i.upper i.curvature v) (massCap i.extra i.extraCurve v))
  if x > 15*unit/100 || i.localCaps.isEmpty then return a
  return min a (i.localCaps.foldl (fun z k ↦ max z (massCap k.upper k.curve v)) 0)

def concentric (i : Inputs) (a v s : Int) : Int :=
  let kernels := [⟨i.upper,i.curvature⟩,⟨i.extra,i.extraCurve⟩] ++
    (if i.factor == 2 && s ≤ 15*unit/100 then i.localCaps else [])
  kernels.foldl (fun acc (k : Cap) ↦
    let h := unit-mulUp k.curve (mulUp s s)
    let seed := unit-mulUp k.curve v
    if 0 < h && h ≤ seed then min acc (divUp (k.upper-mul a (seed-h)) h) else acc) (arc i s)

def peak (i : Inputs) : Int :=
  let r2 := mulUp i.radius i.radius
  let u := if mulUp i.extraCurve r2 ≤ unit then min i.upper i.extra else i.upper
  if !i.localCaps.isEmpty && i.localCaps.all (fun k ↦ mulUp k.curve r2 ≤ unit) then
    min u (i.localCaps.foldl (fun acc k ↦ max acc k.upper) 0)
  else u

def overlapBound (p : Overlap) (a v : Int) : Int :=
  max 0 (p.upper-mul a (max 0 (p.atZero-mulUp p.curve v)))

structure Box where
  pl : Int
  ph : Int
  xl : Int
  xh : Int

def credit (i : Inputs) (x : Int) : Int :=
  2*x-4*mulUp x (sqrtUp x)-mulUp x x-mulUp (2*i.curvature) (mulUp (mulUp i.radius i.radius) x)

def single (i : Inputs) (box : Box) (a v : Int) (slope : Slope) : Bool := Id.run do
  let r := i.radius
  let r2 := mul r r
  let ρ := sqrtUp (mulUp r r+v)
  let η := sqrtUp (mulUp ρ ρ+v)
  let e := div (mul a r2) (mulUp ρ ρ)
  let e2 := div (mul a (mul ρ ρ)) (mulUp η η)
  let s := slope.radius
  if min e e2 ≤ 0 || s ≤ ρ then return false
  let spread := max 0 (max (mul box.xl (unit/2-mulUp (2*i.curvature) (mulUp r r)))
    (min (credit i box.xl) (credit i box.xh)))
  let V := max 0 (mul (mul a a) spread-mulUp (i.upper-box.ph) (arc i r))
  let h := divUp (mulUp (4*i.factor*i.mass) ρ) (3*e)
  let base := min h box.ph
  let win := if mulUp i.curvature (mulUp ρ ρ) < unit then i.upper else unit
  let far (z : Int) := if z ≤ η then win else min win
    (divUp (divUp (mulUp (4*i.factor*i.mass) η) (3*unit)+divUp i.deficit (dist i (z-η))) e2)
  let tail := if i.factor == 1 then min (2*s) (15*unit/100) else 2*s
  let capρ := arc i ρ
  let ar := divUp unit (dist i r)
  let mut coeff := max ar (divUp (unit+divUp (far tail) e) (dist i tail))
  for jNat in List.range 12 do
    let j : Int := jNat
    let l := if j<6 then s-ρ+ρ*j/6 else s+s*(j-6)/6
    let u := if j<6 then s-ρ+(ρ*(j+1)+5)/6 else s+(s*(j-5)+5)/6
    let gap := max 0 (s-u)
    let height := unit-div (mul gap gap) (mulUp ρ ρ)
    let cap := min (far l) (mulUp height (min capρ (max 0 (arc i (u+ρ)-a))))
    let spill := divUp cap e
    let dl := dist i l
    coeff := max coeff (min (divUp (min unit (divUp (mulUp u u) r2)+spill) dl)
      (ar+divUp spill dl))
  let charge := mulUp i.deficit coeff
  let cross := divUp (mulUp slope.value i.upper+V) (slope.value+box.ph-i.upper)
  let near := min (concentric i a v s) cross
  let mut rhs := base+mulUp (box.ph-base) near+charge-V
  let half := (h+1)/2
  if i.factor == 2 && ρ ≤ 15*unit/1000 && half ≤ box.ph then
    for p in i.overlap do
      rhs := min rhs (half+mulUp (box.ph-half) near+mulUp half (overlapBound p a v)+charge-V)
  return rhs < i.target

def probe (i : Inputs) (b : Box) (a upperA v frac mult : Int) : Bool := Id.run do
  let r := i.radius
  let t := r*frac/100
  let t2 := mul t t
  if mulUp i.curvature (mulUp t t) ≥ unit then return false
  let ρ := sqrtUp (mulUp t t+v)
  let e := div (mul a t2) (mulUp ρ ρ)
  if e≤0 then return false
  let h := divUp (mulUp (4*i.factor*i.mass) ρ) (3*e)
  let target := i.residual+div (mul (4*(i.mass-1)) t) (3*unit)
  let mut tail := unit
  for j in [1,2,3,4,5,6,8,10,12,15,20] do
    let g := r*j/20
    let height := max 0 (unit-div (mul (r-g) (r-g)) (mulUp t t))
    tail := min tail (height+divUp v (mul g g))
  let maxi := if t≤r then b.ph else
    let lam := div (mul r r) (mulUp t t)
    let cap := arc i t
    min i.upper (mulUp lam (min b.ph cap)+mulUp (unit-lam) cap)
  let win := if mulUp (max i.curvature i.extraCurve) (mulUp ρ ρ) < unit then
    min i.upper i.extra else unit
  let s := max (r+t) (t*mult/100)
  if s≤ρ || 2*(s+t)≥398*unit/1000 then return false
  let near := max 0 (concentric i a v s-a)
  let bulk := max 0 (concentric i a v (s+t)-a)
  let cross := mulUp (mulUp upperA tail) (max 0 (concentric i a v (r+t)-a))
  let core := mulUp upperA maxi
  let mut rhs := core+cross+mulUp near (max 0 (bulk-h))+mulUp h (unit-a)
  let η := sqrtUp (mulUp ρ ρ+v)
  let e2 := div (mul a (mul ρ ρ)) (mulUp η η)
  let low := if i.factor==1 then min (s-ρ) (15*unit/100) else s-ρ
  let outer := if η<low && 0<e2 then min win
    (divUp (divUp (mulUp (4*i.factor*i.mass) η) (3*unit)+divUp i.deficit (dist i (low-η))) e2)
    else win
  let coef := max (divUp unit (dist i t)) (divUp (unit+divUp outer e) (dist i low))
  if i.factor==2 && ρ ≤ 15*unit/1000 then
    let half := (h+1)/2
    for p in i.overlap do
      rhs := min rhs (core+cross+mulUp near (max 0 (bulk-half))+
        mulUp half (unit-a+overlapBound p a v))
  return rhs+mulUp coef i.deficit < target

inductive Witness
  | empty | peak | mass | localBound
  | single (index : Nat)
  | probe (frac mult : Int)

inductive Tree
  | leaf (w : Witness)
  | fork (left right : Tree)

def accepted (i : Inputs) (b : Box) (w : Witness) : Bool := Id.run do
  let ph := min b.ph (peak i)
  let a := div b.pl (unit-b.xl)
  let upperA := if b.xh<unit then min (arc i i.radius) (divUp ph (unit-b.xh)) else arc i i.radius
  let v := mulUp (mulUp i.radius i.radius) b.xh
  match w with
  | .empty => return false
  | .peak => return b.pl > ph
  | .mass => return a > upperA
  | .localBound => return !i.localCaps.isEmpty && i.localCaps.all (fun k ↦
      a > (if mulUp k.curve v < unit then divUp k.upper (unit-mulUp k.curve v) else unit))
  | .single index =>
    let some slope := i.slopes[index]? | return false
    return single i {b with ph} a v slope
  | .probe frac mult => return probe i {b with ph} a upperA v frac mult

def clip (i : Inputs) (b : Box) : Box :=
  let pl := max b.pl i.seedLow
  let r2 := mul i.radius i.radius
  let xh := min b.xh (min (unit-div pl (arc i i.radius))
    (divUp (moment i i.radius) (mul (2*mul pl pl) r2)))
  ⟨pl,min b.ph i.upper,b.xl,xh⟩

def Tree.check (i : Inputs) (b : Box) (t : Tree) : Bool :=
  let c := clip i b
  if c.pl>c.ph || c.xh<c.xl then true else
    match t with
    | .leaf w => accepted i c w
    | .fork left right =>
      if 3*(c.ph-c.pl)>c.xh-c.xl then
        let p := (c.pl+c.ph)/2
        left.check i {c with ph:=p} && right.check i {c with pl:=p}
      else
        let x := (c.xl+c.xh)/2
        left.check i {c with xh:=x} && right.check i {c with xl:=x}
termination_by structural t

def replay (i : Inputs) (t : Tree) := t.check i ⟨i.seedLow,i.upper,0,unit⟩

end DiffBases.Certificate
