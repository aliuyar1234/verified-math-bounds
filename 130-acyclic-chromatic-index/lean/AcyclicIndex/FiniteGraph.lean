import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

namespace AcyclicIndex

abbrev Edge := Nat × Nat

def edge (x y : Nat) : Edge := (min x y, max x y)

def circuit (vs : List Nat) : List Edge :=
  vs.zipWith edge (vs.drop 1 ++ vs.take 1)

structure Graph where
  n : Nat
  edges : List Edge
  deriving Repr

namespace Graph

def valid (g : Graph) : Bool :=
  g.edges.all (fun e => e.1 < e.2 && e.2 < g.n) && g.edges.Nodup

def simpleGraph (g : Graph) : SimpleGraph (Fin g.n) where
  Adj x y := x ≠ y ∧ edge x.val y.val ∈ g.edges
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa [edge, Nat.min_comm, Nat.max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def neighbors (g : Graph) (x : Nat) : List Nat :=
  g.edges.filterMap fun (u,v) => if u == x then some v else if v == x then some u else none

def maxDegree (g : Graph) : Nat :=
  ((List.range g.n).map fun v => (g.neighbors v).length).foldl max 0

def idOf (g : Graph) (e : Edge) : Nat := g.edges.idxOf e

def ids (g : Graph) (vs : List Nat) : List Nat := (circuit vs).map g.idOf

/-- Extend a simple path from its least vertex. At closure only the orientation
with smaller second than last vertex is emitted. Fuel bounds the number of new vertices. -/
def search (g : Graph) (start second here : Nat) (revPath : List Nat) : Nat → List (List Nat)
  | 0 => []
  | k+1 =>
    (g.neighbors here).flatMap fun w =>
      if w == start then
        if second < here then [revPath.reverse] else []
      else if start < w && !(revPath.contains w) then
        g.search start second w (w :: revPath) k
      else []

def cycles (g : Graph) : List (List Nat) :=
  (List.range g.n).flatMap fun u =>
    ((g.neighbors u).filter (u < ·)).flatMap fun v =>
      (g.search u v v [v,u] g.n).map g.ids

def touch (a b : Edge) : Bool :=
  a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

def incident (g : Graph) (e : Nat) : List Nat :=
  (List.range g.edges.length).filter fun f => f != e && touch g.edges[e]! g.edges[f]!

end Graph

/-- Zero means uncolored. A hue with zero-based label c is stored as c+1. -/
abbrev State := List Nat

def hue (s : State) (e : Nat) : Nat := s[e]?.getD 0

def bichrom (s : State) (c : List Nat) : Bool :=
  let a := hue s c[0]!
  let b := hue s c[1]!
  a != 0 && b != 0 && a != b && c.length % 2 == 0 &&
    c.zipIdx.all fun (e,i) => hue s e == (if i % 2 == 0 then a else b)

def proper (g : Graph) (s : State) : Bool :=
  (List.range g.edges.length).all fun e => hue s e == 0 ||
    (g.incident e).all fun f => hue s e != hue s f

def acyclic (g : Graph) (s : State) : Bool :=
  proper g s && !g.cycles.any (bichrom s)

def fourSafe (g : Graph) (s : State) : Bool :=
  proper g s && !g.cycles.any (fun c => c.length == 4 && bichrom s c)

/-- Local constraints on a write. Each square containing e is rotated so its
other three edges come in cyclic order after e. -/
structure Constraints where
  incident : List Nat
  squarePaths : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

def Graph.constraints (g : Graph) (e : Nat) : Constraints :=
  ⟨g.incident e, g.cycles.filterMap fun c =>
    if c.length == 4 && c.contains e then
      let i := c.idxOf e
      some (c[(i+1)%4]!, c[(i+2)%4]!, c[(i+3)%4]!)
    else none⟩

def Constraints.permits (t : Constraints) (s : State) (label : Nat) : Bool :=
  let h := label + 1
  t.incident.all (fun f => hue s f != h) &&
    !t.squarePaths.any (fun (f,o,l) =>
      hue s f != 0 && hue s f == hue s l && hue s o == h)

def choices (table : List Constraints) (q : Nat) (s : State) (e : Nat) : List Nat :=
  (List.range q).filter fun c => (table[e]?.getD ⟨[],[]⟩).permits s c

def Graph.table (g : Graph) : List Constraints :=
  (List.range g.edges.length).map g.constraints

end AcyclicIndex
