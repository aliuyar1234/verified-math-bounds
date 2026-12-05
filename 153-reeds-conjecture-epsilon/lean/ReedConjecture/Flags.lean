import ReedConjecture.Certificate
import ReedConjecture.Orbit
import ReedConjecture.Hermite
namespace Reed.Flags
open Six
abbrev Mask := Nat

def edge (m : Mask) (i j : Nat) : Nat := if i == j then 0 else (m >>> edgeIndex i j) % 2

def edgesOf (vs : List Nat) : List (Nat × Nat) :=
  match vs with
  | [] => []
  | v::rest => rest.map (v,·) ++ edgesOf rest

def code (m : Mask) (es : List (Nat × Nat)) :=
  es.foldr (fun (i,j) acc => edge m i j + 2*acc) 0

def root (m t : Nat) := code m (edgesOf (List.range t))
def clique (m t : Nat) : Bool := (edgesOf (List.range t)).all fun (i,j) => edge m i j == 1

def words (vs : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => vs.flatMap fun i => (words vs n).map (i::·)

def extensions (t side : Nat) :=
  let k := (6-t)/2
  (words ((List.range k).map (fun i => t+side*k+i)) k).filter (fun l => decide l.Nodup)

def flagCode (m t side : Nat) : Nat :=
  ((extensions t side).map fun vs =>
    code m ((List.range t).flatMap (fun i => vs.map (i,·)) ++ edgesOf vs)).foldl min 32768

/-- All canonical codes in increasing order for the root sizes used by the squares. -/
def flagAlphabet (t : Nat) : List Nat :=
  if t == 0 then [0,1,3,7]
  else if t == 2 then [0,1,3,4,5,6,7,12,13,15,16,17,19,20,21,22,23,28,29,31]
  else List.range 16

def rankCode (m t side : Nat) := (flagAlphabet t).idxOf (flagCode m t side)

inductive Factor where | B | D | I | Z | Y | U
deriving DecidableEq, Inhabited

def choose2 (n : Nat) := n*(n-1)/2

def factor (m k v : Nat) (f : Factor) : Nat :=
  let pair := edge m 0 v+edge m 1 v
  let missing := k-((List.range k).map fun i => edge m i v).sum
  match f with
  | .B => if pair == 0 then 1 else 0
  | .D => if pair == 1 then 1 else 0
  | .I => if missing == 3 then 1 else 0
  | .Z | .U => choose2 missing
  | .Y => missing-1

abbrev Term := Nat × List Factor × Rat

def monomial (m : Nat) (t : Term) : Rat :=
  if clique m t.1 then
    t.2.2 * (t.2.1.zipIdx t.1 |>.map (fun (f,v) => factor m t.1 v f)).prod
  else 0

def common : List Term := [(4,[],1/30),(4,[.U],23/2160),(4,[.U,.U],355/(144*1080)),(6,[],1/840)]

def firstTerms : List Term := Id.run do
  let mut out : List Term := [(2,[],1/2),(3,[],-1/6)]
  for i in [2:5] do out := (2,List.replicate i .B,1/(3*2^i))::out
  for i in [1:4] do out := (2,.D::List.replicate i .B,(2/3-1/(3*2^i))/2)::out
  for i in [0:3] do
    for j in [0:3-i] do
      for k in [0:3-i-j] do
        let fs := .I :: (List.replicate i .B ++ List.replicate j .Z ++ List.replicate k .Y)
        out := (3,fs,1/(18*2^i*3^(j+k)))::out
  return out ++ common

def secondTerms : List Term := Id.run do
  let mut out := common
  for i in [0:5] do out := (2,List.replicate i .B,1/2^(1+i))::out
  for i in [0:4] do
    for j in [0:4-i] do
      let coeff : Rat := if i+j<3 then 1 else if i==3 then 6 else 3
      out := (3,List.replicate i .B ++ List.replicate j .Y,-coeff/(6*2^i*3^j))::out
  return out

def hermiteTerms (n : Hermite.Node) : List Term := Id.run do
  let d := Hermite.data (K := Rat) n
  let mut out : List Term := [(6,[],1/840)]
  for (p,i) in [d.p0,d.p1,d.p2,d.p3,d.p4].zipIdx do
    out := (2,List.replicate i .B,p/2)::out
  for (t,k) in [d.t0,d.t1,d.t2,d.t3].zipIdx do
    for i in [0:k+1] do
      out := (3,List.replicate i .B ++ List.replicate (k-i) .Y,
        -t/(6*((k+1:Nat):Rat)*2^i*3^(k-i)))::out
  for (q,i) in [d.k0,d.k1,d.k2].zipIdx do
    out := (4,List.replicate i .U,q/(30*6^i))::out
  return out

inductive Offer where | first | second | hermite (node : Hermite.Node)

def Offer.terms : Offer → List Term
  | .first => firstTerms
  | .second => secondTerms
  | .hermite n => hermiteTerms n

inductive Selector where
  | pattern (roots rootType subset : Nat)
  | degree (scale : Nat) (flip : Bool)

structure Selection where
  anchor : Rat
  left : Rat
  right : Rat
  edge : Rat

def select (m : Nat) : Selector → Selection
  | .pattern t rt ss =>
    let f := fun v => (ss >>> (code m ((List.range t).map (·,v)))) % 2
    ⟨if root m t == rt then 1 else 0, f t, f (t+1), edge m t (t+1)⟩
  | .degree k flip =>
    let mark := fun i j l =>
      let a : Rat := edge m i j
      let b : Rat := edge m i l
      let x : Rat := 1-100*(a+b)/k+10000*a*b/(k:Rat)^2
      if flip then 1-x else x
    ⟨1,mark 0 2 3,mark 1 4 5,edge m 0 1⟩

inductive Key where
  | offer (g : Offer)
  | hereditary (s : Selector) (j : Nat)
  | split (s : Selector) (rho : Nat) (l r : Bool) (useCredit : Bool)
  | square (t rt unit : Nat) (vector : List Int)
  | sparse (t rt percent : Nat)

def yes (p : Bool) : Rat := if p then 1 else 0

/-- Parameter-free coefficient, anchor coefficient, clique coefficient and interval cost. -/
structure Entry where
  base : Rat
  anchor : Rat
  clique : Rat
  cost : Cost

def entry (m : Mask) : Key → Entry
  | .offer g => ⟨(g.terms.map (monomial m)).sum,0,0,.zero⟩
  | .square t rt unit vec =>
    let v : Rat := vec[rankCode m t 0]?.getD 0
    let w : Rat := vec[rankCode m t 1]?.getD 0
    ⟨if root m t == rt then v*w/(unit:Rat)^2 else 0,0,0,.zero⟩
  | .sparse t rt s =>
    ⟨if root m t == rt then (edge m t (t+1):Rat)-s/100 else 0,0,0,.zero⟩
  | .hereditary sel j =>
    let a := select m sel
    ⟨a.anchor*(a.left*a.right*a.edge-(j:Rat)/20*a.left),a.anchor,0,.hereditary j⟩
  | .split sel ratio l r useCredit =>
    let a := select m sel
    let rho : Rat := ratio/100
    let ca := 1/rho-(1+1/rho)*yes l
    let cb := rho-(1+rho)*yes r
    let aa := a.left*a.right
    let bb := (1-a.left)*(1-a.right)
    let ab := a.left*(1-a.right)
    let h := 1-a.edge
    ⟨a.anchor*(ca*aa*h/2+cb*bb*h/2-ab*h+yes l*(1+1/rho)*aa/4+yes r*(1+rho)*bb/4),
      a.anchor,a.anchor*(yes l*(1+1/rho)*a.left+yes r*(1+rho)*(1-a.left))/2,
      if useCredit then .partition ratio l.toNat r.toNat else .edges⟩

def rowValue (m : Mask) (k : Key) (lo hi z : Rat) : Rat :=
  let t := entry m k
  t.base+t.anchor*t.cost.eval lo hi z+t.clique*(1-lo)

end Reed.Flags
