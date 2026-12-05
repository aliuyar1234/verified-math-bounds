import MinimumOverlap.Scalar

namespace MinimumOverlap.Certificate.Dual

inductive Move where
  | triangle (j k q : Nat)
  | small (j q : Nat)
  | dilate (j w m q : Nat)
deriving Repr

/-- The two children store the even and odd lag indices respectively. -/
inductive Coeffs where
  | leaf (a : Int)
  | split (even odd : Coeffs)

def Coeffs.fromArray (v : Array Int) (depth start stride : Nat) : Coeffs :=
  match depth with
  | 0 => .leaf (v[start]?.getD 0)
  | d+1 => .split (fromArray v d start (2*stride))
      (fromArray v d (start+stride) (2*stride))

def Coeffs.bump (v : Coeffs) (i : Nat) (w : Int) : Coeffs :=
  match v with
  | .leaf a => .leaf (a+w)
  | .split even odd =>
      if i%2 = 0 then .split (even.bump (i/2) w) odd
      else .split even (odd.bump (i/2) w)

def Coeffs.positiveSum : Coeffs → Int
  | .leaf a => max 0 a
  | .split left right => left.positiveSum + right.positiveSum

open Coeffs

/-- Add the unnormalized triangular weights with the given centre and width. -/
def addTent (v : Coeffs) (center width : Nat) (w : Int) : Coeffs :=
  (List.range (2*width-1)).foldl (fun a i =>
    bump a (center+i+1-width) (w * (min (i+1) (2*width-1-i) : Nat))) v

def Move.inRange (P : Nat) : Move → Bool
  | .triangle j k _ => 0 < j && 0 < k && j+k ≤ P
  | .small j _ => 0 < j && j ≤ P
  | .dilate j w m _ => 0 < j && 0 < w && 2 ≤ m && (j+1)*w*m ≤ P+1

def applyMove (v : Coeffs) : Move → Coeffs
  | .triangle j k q => bump (bump (bump v j q) k q) (j+k) (-(q:Int))
  | .small j q => bump (bump v 0 (3*j*q : Nat)) j (-(q:Int))
  | .dilate j w m q => addTent (addTent v (j*w) w (m^3*q : Nat)) (j*w*m) (w*m) (-(q:Int))

def residualVector (base : Array Int) (l u : Nat) (moves : List Move) : Coeffs :=
  let v := (List.range 24).foldl (fun a i =>
    bump a i (((l : Int)-u) * ((if i = 0 then 24 else 2*(24-i)) : Nat))) (Coeffs.fromArray base 9 0 1)
  moves.foldl applyMove v

/-- All input coefficients share one positive integer denominator. The branch
terms have already been scaled by the square of the central tent width. -/
def boundNumerator (base : Array Int) (cost : Int) (l u : Nat)
    (branchCost : Int) (moves : List Move) : Int :=
  cost + branchCost + (residualVector base l u moves).positiveSum

end MinimumOverlap.Certificate.Dual
