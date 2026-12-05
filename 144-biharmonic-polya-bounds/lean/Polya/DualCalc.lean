import Mathlib.Data.Nat.Choose.Basic

import Lean
import Std

namespace Polya.Dual

open Lean Elab Term

/-- Turn compact decimal input into ordinary kernel literals at elaboration time. -/
elab "ints%" s:str : term => do
  let some xs := (s.getString.splitOn " ").filter (· != "") |>.mapM String.toInt?
    | throwError "expected integers"
  return toExpr xs.toArray

abbrev Rows := List (Array Int)
abbrev Factors := Array Rows
/-- The factor 4 clears denominators. Each upper-triangular entry already carries
its multiplicity (one on the diagonal, two elsewhere). -/
structure Entry where
  block : Nat
  row : Nat
  col : Nat
  weight : Int
deriving Inhabited

/-- Slot 5*j+p lists the entries multiplying moment j at power p.
Labels 0 and 35 are the occupation and the constant. -/
abbrev System := List (List Entry)
abbrev Poly := Array Int

def width := 36
def scale : Int := 40000000000000000

def lookup {α : Type*} (fallback : α) : List α → Nat → α
  | [], _ => fallback
  | x :: _, 0 => x
  | _ :: xs, k+1 => lookup fallback xs k

/-- The factor data are stored by column. Missing coordinates are zero. -/
def columnDot : List Int → List Int → Int
  | x :: xs, y :: ys => x*y + columnDot xs ys
  | _, _ => 0

def gramEntry (columns : Rows) (a b : Nat) : Int :=
  columnDot (lookup #[] columns a).toList (lookup #[] columns b).toList

def addTests (P : Poly) (S : System) (F : Factors) : Poly :=
  (List.zipWith (fun initial (terms : List Entry) => terms.foldl (fun x (e : Entry) =>
    x + e.weight * gramEntry (lookup [] F.toList e.block) e.row e.col) initial) P.toList S).toArray

def blank : Poly := Array.replicate (width*5) 0

/-- The globally valid affine form starts with one copy of the occupation. -/
def addLinks (weights : Array Int) (links : Array (List (Nat × Nat × Int))) : Poly :=
  (List.range links.size).foldl (fun acc b => links[b]!.foldl (fun p (j,k,c) =>
    p.modify (5*j+k) (fun v => v - 400000000 * weights[b]! * c)) acc) (blank.set! 0 scale)

def tailBase (base : Poly) : Poly :=
  Array.ofFn (n := 180) (fun i => base[5*(i.val/5)+(4-i.val%5)]!)

/-- 24 d⁴ times the degree-four Bernstein control of r^p on cell k
with step n/d. -/
def control (n d k h p : Nat) : Int :=
  (↑((List.range (min h p+1)).foldl (fun v j => v +
    h.choose j * p.choose j * (24/((4:Nat).choose j)) * k^(p-j)) 0) : Int) *
      (n:Int)^p * (d:Int)^(4-p)

structure Powers where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
deriving Inhabited

def atLabel : Nat → List Int → Powers
  | 0, a::b::c::d::e::_ => ⟨a,b,c,d,e⟩
  | k+1, _::_::_::_::_::xs => atLabel k xs
  | _, _ => ⟨0,0,0,0,0⟩

def weightsAt (n d k h : Nat) : Powers :=
  ⟨control n d k h 0, control n d k h 1, control n d k h 2,
   control n d k h 3, control n d k h 4⟩

def pairing (p w : Powers) : Int :=
  p.c0*w.c0 + p.c1*w.c1 + p.c2*w.c2 + p.c3*w.c3 + p.c4*w.c4

def entryAt (lhs rhs adj : Poly) (n d k h : Nat) : Nat → Int :=
  let a := weightsAt n d k (min h 4)
  let b := weightsAt n d k (h-1)
  fun j => ((5-h:Nat):Int)*pairing (atLabel j lhs.toList) a +
    (h:Int)*pairing (atLabel j rhs.toList) b + (120*(d:Int)^4)*(atLabel j adj.toList).c0

def supported (sign : Int) (x : Int) : Int :=
  if sign = 1 then max 0 x else x.natAbs

def boundsAt (nonnegative : Array Int) (lhs rhs adj : Poly) (n d k h : Nat) : Int :=
  let v := entryAt lhs rhs adj n d k h
  max 0 (v 0 + ((List.range 34).map fun i => supported nonnegative[i+1]! (v (i+1))).sum)

structure Spec where
  signs : Array Int
  links : Array (List (Nat × Nat × Int))
  globalTests : System
  localTests : System
  homogeneousTests : System
  finiteCount : Nat
  tailCount : Nat

def Spec.base (s : Spec) (weights : Array Int) (globalRows : Factors) :=
  addTests (addLinks weights s.links) s.globalTests globalRows

def stepNum (_s : Spec) (tail : Bool) := if tail then 20 / ((20:Nat).gcd (33*_s.tailCount)) else 33 / ((33:Nat).gcd (20*_s.finiteCount))
def stepDen (s : Spec) (tail : Bool) := if tail then 33*s.tailCount / ((20:Nat).gcd (33*s.tailCount)) else 20*s.finiteCount / ((33:Nat).gcd (20*s.finiteCount))

def cellBase (base : Poly) (tail : Bool) := if tail then tailBase base else base
def cellSystem (s : Spec) (tail : Bool) := if tail then s.homogeneousTests else s.localTests

structure Expansion (base : Poly) (system : System) where
  rows : Factors
  poly : Poly
  valid : addTests base system rows = poly

/-- All six controls carry their integer residual and constant, together with a proof
from their two endpoint factorizations and their homogeneous correction. -/
structure Cell (s : Spec) (base : Poly) (tail : Bool) (k : Nat) where
  left : Expansion (cellBase base tail) (cellSystem s tail)
  right : Expansion (cellBase base tail) (cellSystem s tail)
  fix : Fin 6 → Expansion blank s.homogeneousTests
  residual : Fin 6 → Int
  constant : Fin 6 → Int
  checked : ∀ h : Fin 6,
    boundsAt s.signs left.poly right.poly (fix h).poly
      (stepNum s tail) (stepDen s tail) k h = residual h ∧
    entryAt left.poly right.poly (fix h).poly (stepNum s tail) (stepDen s tail) k h 35 = constant h

/-- The denominator of a computed control bound. -/
def denominator (d : Nat) : Int := 120 * (d:Int)^4 * scale

end Polya.Dual

