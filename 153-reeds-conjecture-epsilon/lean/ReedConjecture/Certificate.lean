import Init
namespace Reed

/-- A fixed-width binary encoding of 156 signed rational numerators, with a common denominator. -/
structure Packed where
  width : Nat
  offset : Nat
  denominator : Nat
  bits : Nat
deriving Inhabited

def Packed.integer (p : Packed) (i : Nat) : Int :=
  Int.ofNat ((p.bits >>> (192*i)) % (2^192)) - p.offset

/-- Expand 156 adjacent fields to 192-bit spacing, moving groups of
128, 64, ..., 1 fields. No signed arithmetic enters this encoding. -/
def spaced (width bits : Nat) : Nat :=
  [128,64,32,16,8,4,2,1].foldl (fun x n =>
    let repeatMask := (2^(192*256)-1)/(2^(2*n*192)-1)
    let low := x &&& ((2^(n*width)-1)*repeatMask)
    low ||| ((x ^^^ low) <<< (n*(192-width)))) bits

inductive Cost where
  | zero
  | hereditary (slope : Nat)
  | edges
  | partition (ratio left right : Nat)
deriving Inhabited, DecidableEq

def primitive (c k x y : Rat) := c*(y-x)+k*(y*y-x*x)/2

def lesserIntegral (c k d j x y : Rat) : Rat :=
  let cross := max x (min y ((d-c)/(k-j)))
  let piece := fun a b => if c+k*((a+b)/2) ≤ d+j*((a+b)/2)
    then primitive c k a b else primitive d j a b
  piece x cross + piece cross y

def inverseIntegral (v e w : Rat) : Rat :=
  let d := (e+max (e/3+w) (e/2+3*w/4))*8/5
  let a := min v (2*w)
  let b := min v (6*w)
  lesserIntegral (2*e+w) 1 d (4/5) 0 a +
    lesserIntegral (2*e+3*w/2) (3/4) d (4/5) a b +
    lesserIntegral (2*e+3*w/5) (9/10) d (4/5) b v

def hcost (slope : Nat) (lo hi z : Rat) : Rat :=
  let v : Rat := slope / 20
  let e := z*hi
  let w := 1-lo
  let kp := fun a => 2*z*a*v+(v*v+(1-a)^2)/2
  min (max (kp lo) (kp hi)) (min (inverseIntegral v e w) (2*e*v+e*w+(v-2*(e-w)/3)^2/2))

def splitCredit (e rho left right : Rat) : Rat :=
  let p := rho/(1+rho)
  let u := fun (t l : Rat) => min 1 ((1-l)/t)+l/(2*t)
  let beta := 1-1/(1/(u p left)+1/(u (1-p) right))
  let t := if beta > 0 then min 1 (e/beta) else 1
  e*t-beta*t*t/2

def Cost.eval (lo hi z : Rat) : Cost → Rat
  | .zero => 0
  | .hereditary j => hcost j lo hi z
  | .edges => z*hi*(1-z*hi)
  | .partition k a b => z*hi-splitCredit (z*hi) (k/100) a b

structure Row where
  offer : Bool
  cost : Cost
  base : Packed
  anchor : Packed
  clique : Packed
deriving Inhabited

structure Witness where
  lo : Rat
  hi : Rat
  z : Rat
  unit : Nat
  rows : List (Row × Nat)

def weightSum (w : Witness) : Nat :=
  (w.rows.map fun (r,m) => if r.offer then m else 0).sum

def scaledTerms (w : Witness) : List (Packed × Rat) :=
  w.rows.flatMap fun (r,m) =>
    let k : Rat := (if r.offer then (1:Rat) else -1)*m*w.unit
    [(r.base,k/r.base.denominator),
     (r.anchor,k*r.cost.eval w.lo w.hi w.z/r.anchor.denominator),
     (r.clique,k*(1-w.lo)/r.clique.denominator)]

/-- Each column has 156 base-2^192 digits, one per orbit. -/
def radix : Nat := 2^192
def ones : Nat := (radix^156-1)/(radix-1)
def bias : Nat := 2^191

def Packed.valid (p : Packed) : Bool :=
  p.width ≤ 192 && p.denominator > 0 &&
    (p.bits &&& ((2^p.width-1)*ones)) == p.bits

/-- Add the same bias to every lane. The absolute bound excludes cross-lane carries,
including when a multiplier or a column entry is negative. -/
def checkCoefficients (sizes : Packed) (w : Witness) (target : Rat) (strict : Bool) : Bool := Id.run do
  if w.unit == 0 || weightSum w != 10^10 then return false
  let ts := scaledTerms w
  if !(ts.all fun (p,k) => p.valid && k.den == 1) || !sizes.valid then return false
  let scaled := target*w.unit*(10^10:Rat)
  if scaled.den != 1 then return false
  let terms := (sizes,-scaled.num) :: (ts.map fun (p,k) => (p,k.num))
  let absolute := terms.foldl (fun b (p,k) => b + (2^p.width+p.offset)*k.natAbs) 1
  if absolute ≥ bias then return false
  let packed := terms.foldl (fun (b : Int) (p,k) =>
    b + k*((p.bits:Int)-(p.offset:Int)*ones)) (((bias-strict.toNat)*ones:Nat):Int)
  let value := packed.toNat
  let highBits := bias*ones
  return packed ≥ 0 && value &&& highBits == highBits &&
    (strict || (List.range 156).any (fun i => (value >>> (192*i)) % radix == bias))

def checksReed (sizes : Packed) (w : Witness) : Bool :=
  checkCoefficients sizes w (w.z*w.hi+1/1000000) true

def checksMinimum (sizes : Packed) (w : Witness) (target : Rat) : Bool :=
  checkCoefficients sizes w target false
end Reed
