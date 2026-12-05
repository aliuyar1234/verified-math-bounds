import ReedConjecture.EdgePlanes
namespace Reed.Bitmap
open Flags
def cond (es : List Nat) (k : Nat) : Nat :=
  match es with
  | [] => live
  | e::rest => (if k%2 == 1 then e else live ^^^ e) &&& cond rest (k/2)

def edgeList (es : List (Nat × Nat)) := es.map (fun (i,j) => ep i j)
def rootMask (t rt : Nat) := cond (edgeList (edgesOf (List.range t))) rt

def patternMask (t v ss : Nat) :=
  let es := (List.range t).map (fun i => ep i v)
  (List.range (2^t)).foldl (fun b i => if ss.testBit i then b ||| cond es i else b) 0

def flagMask (t side k : Nat) :=
  (extensions t side).foldl (fun b vs =>
    let es := (List.range t).flatMap (fun i => vs.map (i,·)) ++ edgesOf vs
    b ||| cond (edgeList es) k) 0

def gram (t rt a b : Nat) : Nat :=
  counts (rootMask t rt &&& flagMask t 0 a &&& flagMask t 1 b)

abbrev Parts := List (Nat × Rat)
def integrate (p : Parts) : Rat :=
  (p.map fun (m,w) => (counts m:Rat)*w).sum

def degreeParts (k : Nat) (flip : Bool) (x y : Nat) : Parts :=
  let a : Rat := 1-100/(k:Rat)
  let val := fun (q : Rat) => if flip then 1-q else q
  [((live ^^^ x) &&& (live ^^^ y),val 1),(x ^^^ y,val a),(x &&& y,val (a*a))]

def selection (s : Selector) : Nat × Nat × Parts × Parts :=
  match s with
  | .pattern t rt ss =>
    let x := patternMask t t ss
    let y := patternMask t (t+1) ss
    (rootMask t rt,ep t (t+1),[(x,1),(live ^^^ x,0)],[(y,1),(live ^^^ y,0)])
  | .degree k f =>
    (live,ep 0 1,degreeParts k f (ep 0 2) (ep 0 3),degreeParts k f (ep 1 4) (ep 1 5))

def mulParts (u v : Parts) : Parts := u.flatMap (fun (x,a) =>
  v.filterMap (fun (y,b) => if a*b == 0 then none else some (x &&& y,a*b)))

def restrictMask (s : Nat) (ls : Parts) := ls.map fun (b,w) => (b &&& s,w)
def complementWeights (ls : Parts) : Parts := ls.map (fun (x,a) => (x,1-a))

def ownStats (s : Selector) : Rat × Rat × Rat :=
  let (rt,e,x,y) := selection s
  (counts rt, integrate (restrictMask rt (x.filter (fun t => t.2 != 0))),
    integrate (restrictMask (rt &&& e) (mulParts x y)))

def splitStats (s : Selector) (rho : Rat) (l r : Bool) : Rat × Rat × Rat := Id.run do
  let (rt,e,x,y) := selection s
  let a := yes l
  let b := yes r
  let ca := 1/rho-(1+1/rho)*a
  let cb := rho-(1+rho)*b
  let aa := mulParts x y
  let bb := mulParts (complementWeights x) (complementWeights y)
  let ab := mulParts x (complementWeights y)
  let h := rt &&& (live ^^^ e)
  let R : Rat := counts rt
  let X := integrate (restrictMask rt (x.filter (fun t => t.2 != 0)))
  let base := ca*integrate (restrictMask h aa)/2+cb*integrate (restrictMask h bb)/2-
    integrate (restrictMask h ab)+a*(1+1/rho)*integrate (restrictMask rt aa)/4+
    b*(1+rho)*integrate (restrictMask rt bb)/4
  return (base,R,(a*(1+1/rho)*X+b*(1+rho)*(R-X))/2)

def factorParts (k v : Nat) (f : Factor) : Parts :=
  let missing := fun i => live ^^^ ep i v
  let neither :=  missing 0 &&& missing 1
  let triple := neither &&& missing 2
  let ps := (edgesOf (List.range k)).map (fun (i,j) => (missing i &&& missing j,(1:Rat)))
  match f with
  | .B => [(neither,1)]
  | .D => [(ep 0 v ^^^ ep 1 v,1)]
  | .I => [(triple,1)]
  | .Z | .U => ps
  | .Y => (triple,-1)::ps

def monomialTotal (t : Term) : Rat :=
  let k := t.1
  let root := rootMask k (2^(choose2 k)-1)
  let parts := t.2.1.zipIdx k |>.foldl (fun acc (f,i) => mulParts acc (factorParts k i f)) [(root,(1:Rat))]
  integrate parts*t.2.2

def squareTotal (g : Nat → Nat → Nat → Nat → Nat) (t rt unit : Nat) (vec : List Int) : Rat :=
  let entries := ((flagAlphabet t).zip vec).filter (fun z => z.2 != 0)
  let part := entries.foldl (fun total (i,a) => total + entries.foldl (fun v (j,b) =>
    v + a*b*(g t rt i j:Int)) 0) 0
  (part:Rat)/(unit:Rat)^2

def compile (g : Nat → Nat → Nat → Nat → Nat) : Key → Entry
  | .offer o => ⟨(o.terms.map monomialTotal).sum,0,0,.zero⟩
  | .sparse t rt s =>
    let mask := rootMask t rt
    ⟨(counts (mask &&& ep t (t+1)):Rat) - (s:Rat)/100*(counts mask:Rat),0,0,.zero⟩
  | .hereditary sel j =>
    let (a,x,y) := ownStats sel
    ⟨y-(j:Rat)/20*x,a,0,.hereditary j⟩
  | .square t rt unit vec => ⟨squareTotal g t rt unit vec,0,0,.zero⟩
  | .split sel ratio l r credit =>
    let (b,a,w) := splitStats sel ((ratio:Rat)/100) l r
    ⟨b,a,w,if credit then .partition ratio l.toNat r.toNat else .edges⟩

def packedRat (p : Packed) : Rat := ((p.bits:Int)-(p.offset:Int)*ones : Int) / (p.denominator:Rat)

def rowAgrees (r : Row) (k : Key) (g : Nat → Nat → Nat → Nat → Nat) : Bool :=
  let actual := compile g k
  actual.base == packedRat r.base && actual.anchor == packedRat r.anchor &&
    actual.clique == packedRat r.clique &&
    r.offer == (match k with | .offer _ => true | _ => false) &&
    decide (r.cost = actual.cost)
end Reed.Bitmap
