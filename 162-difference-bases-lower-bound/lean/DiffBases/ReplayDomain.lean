import DiffBases.Certificate.Replay

namespace DiffBases.Certificate

/-- Only the inner branch of the arc routine calls the second-moment routine. -/
def arcDomain (i : Inputs) (s : Int) : Bool :=
  0 < s && (398*unit/1000 ≤ 2*s || 0 < dist i (2*s))

private def farDomain (i : Inputs) (η z : Int) : Bool :=
  z ≤ η || 0 < dist i (z-η)

private def singleDomain (i : Inputs) (b : Box) (a v : Int) (slope : Slope) : Bool := Id.run do
  let r := i.radius
  let ρ := sqrtUp (mulUp r r+v)
  let η := sqrtUp (mulUp ρ ρ+v)
  let e := div (mul a (mul r r)) (mulUp ρ ρ)
  let e2 := div (mul a (mul ρ ρ)) (mulUp η η)
  let s := slope.radius
  let tail := if i.factor == 1 then min (2*s) (15*unit/100) else 2*s
  return 0 < e && 0 < e2 && r ≤ s && ρ < s && η < 398*unit/1000 &&
    2*s < 398*unit/1000 && 0 < dist i r && 0 < dist i tail && farDomain i η tail &&
    0 < slope.value+b.ph-i.upper && arcDomain i s && arcDomain i ρ &&
    (List.range 12).all (fun n ↦
      let j : Int := n
      let l := if j<6 then s-ρ+ρ*j/6 else s+s*(j-6)/6
      let u := if j<6 then s-ρ+(ρ*(j+1)+5)/6 else s+(s*(j-5)+5)/6
      0 < dist i l && farDomain i η l && arcDomain i (u+ρ))

private def probeDomain (i : Inputs) (a v frac mult : Int) : Bool := Id.run do
  let r := i.radius
  let t := r*frac/100
  let ρ := sqrtUp (mulUp t t+v)
  let η := sqrtUp (mulUp ρ ρ+v)
  let e := div (mul a (mul t t)) (mulUp ρ ρ)
  let e2 := div (mul a (mul ρ ρ)) (mulUp η η)
  let s := max (r+t) (t*mult/100)
  let low := if i.factor==1 then min (s-ρ) (15*unit/100) else s-ρ
  return 0 < t && 0 < mul t t && 0 < e && ρ < s && η < 398*unit/1000 &&
    2*(s+t) < 398*unit/1000 && 0 < dist i t && 0 < dist i low &&
    (e2 ≤ 0 || farDomain i η low) && arcDomain i s && arcDomain i (s+t) &&
    arcDomain i (r+t) && arcDomain i t &&
    ([1,2,3,4,5,6,8,10,12,15,20] : List Int).all (fun j ↦
      let g := r*j/20
      0 < g && g ≤ r && 0 < mul g g)

/-- Positivity of every integer denominator on which a mathematical division
bound is based, for the radius and witness actually used at a surviving leaf. -/
def witnessDomain (i : Inputs) (b : Box) (w : Witness) : Bool := Id.run do
  let ph := min b.ph (peak i)
  let a := div b.pl (unit-b.xl)
  let v := mulUp (mulUp i.radius i.radius) b.xh
  if !(0 < b.pl && 0 ≤ b.xl && b.xl < unit && b.xh ≤ unit && arcDomain i i.radius) then
    return false
  match w with
  | .empty => return false
  | .peak | .mass | .localBound => return true
  | .single index =>
    let some slope := i.slopes[index]? | return false
    return singleDomain i {b with ph} a v slope
  | .probe frac mult => return probeDomain i a v frac mult

def Tree.checkDomain (i : Inputs) (b : Box) (t : Tree) : Bool :=
  let c := clip i b
  if c.pl>c.ph || c.xh<c.xl then true else
    match t with
    | .leaf w => witnessDomain i c w
    | .fork left right =>
      if 3*(c.ph-c.pl)>c.xh-c.xl then
        let p := (c.pl+c.ph)/2
        left.checkDomain i {c with ph:=p} && right.checkDomain i {c with pl:=p}
      else
        let x := (c.xl+c.xh)/2
        left.checkDomain i {c with xh:=x} && right.checkDomain i {c with xl:=x}
termination_by structural t

def rootDomain (i : Inputs) (t : Tree) := t.checkDomain i ⟨i.seedLow,i.upper,0,unit⟩

end DiffBases.Certificate
