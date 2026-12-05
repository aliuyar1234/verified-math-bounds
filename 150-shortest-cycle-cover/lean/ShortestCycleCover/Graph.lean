import ShortestCycleCover.RatTools

namespace ShortestCycleCover

/-- Edges have distinct IDs, including parallel edges. Endpoints may coincide. -/
structure Graph where
  n : Nat
  m : Nat
  tail : Fin m → Fin n
  head : Fin m → Fin n

namespace Graph

abbrev Edge (G : Graph) := Fin G.m
abbrev Vertex (G : Graph) := Fin G.n
abbrev Mask (G : Graph) := G.Edge → Bool
abbrev vertices (G : Graph) := List.finRange G.n
abbrev edges (G : Graph) := List.finRange G.m

def indicator (b : Bool) : Rat := if b then 1 else 0
def size (G : Graph) (f : G.Mask) : Nat := (G.edges.filter f).length

def degree (G : Graph) (f : G.Mask) (v : G.Vertex) : Nat :=
  (G.edges.map fun e => if f e then
    (decide (G.tail e = v)).toNat + (decide (G.head e = v)).toNat else 0).sum

def parity (xs : List α) (f : α → Bool) : Bool :=
  (xs.map f).foldr Bool.xor false

theorem parity_xor (xs : List α) (f g : α → Bool) :
    parity xs (fun x => f x ^^ g x) = (parity xs f ^^ parity xs g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [parity, List.map_cons, List.foldr_cons] at *
    rw [ih]
    generalize f a = p; generalize g a = q
    generalize (xs.map f).foldr Bool.xor false = r
    generalize (xs.map g).foldr Bool.xor false = s
    cases p <;> cases q <;> cases r <;> cases s <;> rfl

def cut (G : Graph) (S : G.Vertex → Bool) : G.Mask :=
  fun e => S (G.tail e) ^^ S (G.head e)

def endParity (G : Graph) (v : G.Vertex) : G.Mask :=
  G.cut (fun w => decide (w = v))

def Even (G : Graph) (f : G.Mask) :=
  ∀ v, parity G.edges (fun e => f e && G.endParity v e) = false

theorem even_xor {G : Graph} {f g : G.Mask} (hf : G.Even f) (hg : G.Even g) :
    G.Even (fun e => f e ^^ g e) := by
  intro v
  have distrib (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
    cases a <;> cases b <;> cases c <;> rfl
  simp only [distrib, parity_xor, hf v, hg v, Bool.false_xor]

structure Flow (G : Graph) where
  fst : G.Mask
  snd : G.Mask
  fst_even : G.Even fst
  snd_even : G.Even snd

def Flow.support {G : Graph} (q : G.Flow) : G.Mask := fun e => q.fst e || q.snd e

structure Cover (G : Graph) where
  red : G.Mask
  green : G.Mask
  blue : G.Mask
  red_even : G.Even red
  green_even : G.Even green
  blue_even : G.Even blue
  covers : ∀ e, (red e || green e || blue e) = true

def Cover.multiplicity {G : Graph} (C : G.Cover) (e : G.Edge) : Nat :=
  (C.red e).toNat + (C.green e).toNat + (C.blue e).toNat

def Cover.length {G : Graph} (C : G.Cover) : Nat := (G.edges.map C.multiplicity).sum

def IsShortest {G : Graph} (C : G.Cover) := ∀ other : G.Cover, C.length ≤ other.length

def coverA {G : Graph} (F : G.Mask) (evenF : G.Even F) (q : G.Flow)
    (external : ∀ e, F e = false → q.support e = true) : G.Cover where
  red e := q.fst e ^^ F e
  green e := q.snd e ^^ F e
  blue e := (q.fst e ^^ q.snd e) ^^ F e
  red_even := even_xor q.fst_even evenF
  green_even := even_xor q.snd_even evenF
  blue_even := even_xor (even_xor q.fst_even q.snd_even) evenF
  covers e := by
    have := external e
    unfold Flow.support at this
    by_cases a : F e <;> by_cases b : q.fst e <;> by_cases c : q.snd e <;> simp_all

theorem coverA_multiplicity {G : Graph} (F : G.Mask) (evenF : G.Even F)
    (q : G.Flow) (ext : ∀ e, F e = false → q.support e = true) (e : G.Edge) :
    (coverA F evenF q ext).multiplicity e =
      (if F e then (if q.support e then 1 else 3) else 2) := by
  have := ext e
  simp only [Cover.multiplicity, coverA, Flow.support] at *
  by_cases a : F e <;> by_cases b : q.fst e <;> by_cases c : q.snd e <;> simp_all [Bool.toNat]

def coverB {G : Graph} (F U W : G.Mask) (ef : G.Even F) (eu : G.Even U)
    (ew : G.Even W) (external : ∀ e, F e = false → (U e || W e) = true) : G.Cover where
  red := U
  green e := U e ^^ F e
  blue := W
  red_even := eu
  green_even := even_xor eu ef
  blue_even := ew
  covers e := by
    have := external e
    by_cases a : F e <;> by_cases b : U e <;> by_cases c : W e <;> simp_all

theorem coverB_multiplicity {G : Graph} (F U W : G.Mask) (ef : G.Even F)
    (eu : G.Even U) (ew : G.Even W) (ext : ∀ e, F e = false → (U e || W e) = true)
    (e : G.Edge) : (coverB F U W ef eu ew ext).multiplicity e =
      (if F e then 1 + (W e).toNat else 2 * (U e).toNat + (W e).toNat) := by
  simp only [Cover.multiplicity, coverB]
  cases F e <;> cases U e <;> cases W e <;> rfl

def Bridgeless (G : Graph) := ∀ S, G.size (G.cut S) ≠ 1
def OddFive (G : Graph) := G.Bridgeless ∧ ∀ S, G.size (G.cut S) ≠ 3
def Cubic (G : Graph) := ∀ v, G.degree (fun _ => true) v = 3
def Matching (G : Graph) (M : G.Mask) := ∀ v, G.degree M v = 1

def OddFiveAfter (G : Graph) (F : G.Mask) := ∀ S,
  (∀ e, F e = true → G.cut S e = false) →
    G.size (G.cut S) ≠ 1 ∧ G.size (G.cut S) ≠ 3

def Circuit (G : Graph) (C : G.Mask) :=
  G.size C > 0 ∧ (∀ v, G.degree C v = 0 ∨ G.degree C v = 2) ∧
  ∀ S, (∀ e, C e = true → G.cut S e = false) →
    (∀ v, G.degree C v = 2 → S v = true) ∨ (∀ v, G.degree C v = 2 → S v = false)

def fractional (G : Graph) (y : G.Edge → Rat) :=
  (∀ e, 0 ≤ y e) ∧
  (∀ v, total G.edges (fun e => y e * indicator (G.endParity v e)) = 1) ∧
  (∀ S : G.Vertex → Bool, (G.vertices.filter S).length % 2 = 1 →
    1 ≤ total G.edges (fun e => y e * indicator (G.cut S e)))

/-- The matching polytope is used for loopless cubic expansions. -/
structure Edmonds where
  decompose : ∀ (G : Graph) (y : G.Edge → Rat), (∀ e, G.head e ≠ G.tail e) →
    G.n % 2 = 0 → G.fractional y → ∃ d : Distribution G.Mask,
      (∀ M ∈ d.outcomes, G.Matching M ∧ 0 < d.weight M) ∧
      ∀ e, d.mean (fun M => indicator (M e)) = y e

structure Jaeger where
  flow : ∀ G : Graph, G.OddFive → ∃ q : G.Flow, ∀ e, q.support e = true

def sameOutside {G : Graph} (C : G.Mask) (q t : G.Flow) :=
  ∀ e, C e = false → q.support e = t.support e

def zeros {G : Graph} (C : G.Mask) (q : G.Flow) := G.size (fun e => C e && !q.support e)

/-- The unit-thread specialization, valid on every circuit. -/
structure SongZhuUnit where
  improve : ∀ (G : Graph) (C : G.Mask) (q : G.Flow), G.Circuit C →
    ∃ t : G.Flow, sameOutside C q t ∧ 4 * zeros C t + 1 ≤ G.size C

end Graph
end ShortestCycleCover
