import Polya.BernsteinBounds

namespace Polya.GramReplay
open Polya.Bernstein

/-- Transposed integer Gram factors. Each natural number stores one column
using 64-bit zigzag entries. Zero padding is part of the representation. -/
structure Factors where
  rank : Nat
  cols : List Nat
deriving Inhabited

def entry (w : Nat) : Int :=
  let v := w % 18446744073709551616
  if v % 2 = 0 then (v/2 : Nat) else -((v/2+1:Nat):Int)

def dot : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | n+1, a, b => entry a * entry b +
      dot n (a/18446744073709551616) (b/18446744073709551616)

abbrev Row := List (Nat × Nat × Int)
abbrev MatrixForms := List Row
abbrev Vector := List Int

/-- One sparse list of symmetric matrix entries for each moment coordinate. -/
def contract (mat : MatrixForms) (f : Factors) : Vector :=
  mat.map fun row => row.foldl (fun s t => s+t.2.2*dot f.rank
    (f.cols[t.1]?.getD 0) (f.cols[t.2.1]?.getD 0)) 0

def combine (x y : Vector) (a b : Int) := List.zipWith (fun v w => a*v+b*w) x y

structure Basis where
  rows : List Terms
  scale : Nat
  mass : Nat
  cash : Nat
  positive : List Nat
deriving Inhabited

def support (m : Basis) (v : Vector) : Int × Int :=
  let coeffs := m.rows.map (fun ts => ts.foldl (fun s t => s+t.2*(v[t.1]?.getD 0)) 0)
  let cash := coeffs[m.cash]?.getD 0
  let val := coeffs.zipIdx.foldl (fun s (x,i) =>
    if i == m.cash then s else s + (if i == m.mass then x else
      if m.positive.contains i then max 0 x else (x.natAbs:Int))) 0
  (cash,val)

/-- The three vectors before Gram corrections are the link forms for 1, r,
and r². The global vector is mass minus the global side of those links. -/
structure Model where
  low : List MatrixForms
  bases : List MatrixForms
  slopes : List MatrixForms
  globalTests : List MatrixForms
  localBasis : Basis
  globalBasis : Basis
  links : List Link
deriving Inhabited

def linkVec (ls : List Link) (count : ℕ) (p : Option ℕ) (i : ℕ) : Int :=
  let terms := fun (l : Link) =>
    match p with
    | none => l.globalForm
    | some _ => l.localForm
  ls.foldl (fun s l => if p.isNone || p == some l.degree then
    s + l.multiplier*((terms l).foldl (fun t (j,a) => if i == j then t+a else t) 0)
    else s) 0

def global (m : Model) (f : List Factors) : Int × Int :=
  let n := m.globalBasis.rows.length
  let start := (List.range n).map (fun i =>
    (if i == m.globalBasis.mass then (den:Int) else 0)-linkVec m.links n none i)
  support m.globalBasis ((List.zipWith contract m.globalTests f).foldl (fun a b => combine a b 1 1) start)

def orderForms (m : Model) : List Vector :=
  let n := m.localBasis.rows.length
  (List.range 3).map fun p => (List.range n).map (linkVec m.links n (some p))

def shell (m : Model) (ord : List Vector) (g : Geometry) (fs : List Factors) : LocalResult :=
  let n := m.localBasis.rows.length
  let z := List.replicate n (0:Int)
  let l := m.low.length
  let s := m.bases.length
  let coupled := fun (t j : Nat) =>
    let ff := fs.drop (3*l+t*s)
    let pair := List.zipWith (fun (b d : Vector) =>
      combine b d (if j == t then (g.scale:Int)/(if t==0 then 1 else 2) else
        (g.scale:Int)/(if t==0 then 2 else 1))
        (if j == t then g.leftScaled/(if t==0 then 1 else 2) else
          g.rightScaled/(if t==0 then 2 else 1)))
      (List.zipWith contract m.bases ff) (List.zipWith contract m.slopes ff)
    pair.foldl (fun a b => combine a b 1 1) z
  let raw := (List.range 3).map fun j =>
    (List.zipWith (fun (v : Vector) (c : Int) => v.map (·*c)) ord (g.powers[j]!).toList).foldl
      (fun a b => combine a b 1 1) z
  let adjusted := raw.zipIdx.map fun (v,j) =>
    let low := (List.zipWith contract m.low (fs.drop (j*l))).foldl (fun a b => combine a b 1 1) z
    let base := combine v low 1 g.scale
    if !g.inside then base else
      let x := if j<2 then combine base (coupled 0 j) 1 1 else base
      if 0<j then combine x (coupled 1 j) 1 1 else x
  ⟨(raw.map (fun v => (support m.localBasis v).2)).toArray,
    (adjusted.map (support m.localBasis)).toArray⟩

end Polya.GramReplay
