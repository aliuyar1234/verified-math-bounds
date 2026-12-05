import ReedConjecture.Critical
import ReedConjecture.Partition
import ReedConjecture.Flags

namespace Reed.Transfer
open Reed.Critical Reed.Hall Classical
noncomputable section
attribute [local instance] propDecidable

/-- Vertices are precisely 0,...,order-1. The ambient relation is only read there. -/
structure Graph extends Critical.Graph where
  order : Nat

def verts (G : Graph) := List.range G.order
def neighbors (G : Graph) (v : Nat) := (verts G).filter (fun w => decide (G.adj v w))
def delta (G : Graph) := ((verts G).map fun v => (neighbors G v).length).foldl max 0

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => let t := subsets xs; t ++ t.map (x::·)

def omegaG (G : Graph) := (((subsets (verts G)).filter (fun s => decide (s.Pairwise G.adj))).map List.length).foldl max 0

def colourable (G : Graph) (k : Nat) :=
  ∃ f : Nat → Nat, (∀ x ∈ verts G, f x < k) ∧ ∀ x ∈ verts G, ∀ y ∈ verts G, G.adj x y → f x ≠ f y

def choosable (G : Graph) (k : Nat) :=
  ∀ L : Nat → List Nat, (∀ x ∈ verts G, (L x).Nodup ∧ k ≤ (L x).length) →
    ∃ f : Nat → Nat, (∀ x ∈ verts G, f x ∈ L x) ∧ ∀ x ∈ verts G, ∀ y ∈ verts G, G.adj x y → f x ≠ f y

def fourPartite (k : Nat) : Graph where
  order := 4*k
  adj x y := x/4 ≠ y/4
  symm := Ne.symm
  loopless _ := fun h => h rfl

def sparse (G : Graph) (s : Rat) :=
  ∀ x ∈ verts G, (2*edges G.toGraph (neighbors G x) : Nat) ≤ (1-s)*(delta G:Rat)*(delta G-1:Nat)

def padded (G : Graph) (v D : Nat) : Graph where
  order := D
  adj i j := ∃ x y, (neighbors G v)[i]? = some x ∧ (neighbors G v)[j]? = some y ∧ G.adj x y
  symm := by rintro i j ⟨x,y,hx,hy,e⟩; exact ⟨y,x,hy,hx,G.symm e⟩
  loopless := by
    rintro i ⟨x,y,hx,hy,e⟩
    have h : x = y := by grind
    exact G.loopless y (h ▸ e)

abbrev Column := Fin 156 → Rat

def classOf (m : Nat) : Fin 156 :=
  ((List.finRange 156).find? (fun i => (Six.orbit (Six.representatives[i.val]?.getD 0)).testBit m)).getD 0

def sampledMask (H : Graph) (vs : List Nat) : Nat :=
  (Flags.edgesOf (List.range 6)).foldr (fun (i,j) mask =>
    2*mask + (decide (¬H.adj (vs[i]?.getD 0) (vs[j]?.getD 0))).toNat) 0

def mean (H : Graph) (F : Column) : Rat :=
  let samples := (Flags.words (verts H) 6).filter (fun vs => decide vs.Nodup)
  (samples.map (fun vs => F (classOf (sampledMask H vs)))).sum / samples.length

/-- Private comparisons for v use slots M+v*M+j. Unused slots do not affect relative orders. -/
def receives (H : Graph) (order : List Nat) (v : Nat) : Bool :=
  let M := H.order
  let beats := fun w => order.idxOf v < order.idxOf w
  (neighbors H v).all (fun w => decide (beats w)) &&
    (List.range (M-(neighbors H v).length)).all (fun j => decide (beats (M+v*M+j)))

def noOffer (H : Graph) : Rat :=
  let perms := BitmapPermutations (List.range (H.order+H.order*H.order))
  ((perms.countP (fun p => !(verts H).any (receives H p)) : Nat) : Rat)/perms.length
where
  BitmapPermutations : List Nat → List (List Nat)
    | [] => [[]]
    | a::xs => (BitmapPermutations xs).flatMap (fun p => (List.range (p.length+1)).map fun i => p.insertIdx i a)

def validOffer (F : Column) :=
  ∀ ε : Rat, 0 < ε → ∃ M₀ : Nat, ∀ H : Graph, M₀ ≤ H.order → mean H F ≤ noOffer H + ε

def initialBound (G : Graph) (D : Nat) (fs : List Column) (b : Rat) :=
  ∀ v ∈ verts G, ∃ f ∈ fs, b ≤ mean (padded G v D) f

/-- Published graph theorems and graph-independent probabilistic transfers.
All graph-specific offer and row inequalities remain obligations of their users. -/
structure AnalyticTransferAssumptions : Prop where
  reedLargeClique : ∃ D₀ : Nat, ∀ G : Graph, D₀ ≤ delta G →
    10^9*(delta G+1-omegaG G) < delta G+1 →
    colourable G ((delta G+omegaG G+2)/2)
  noelWestWuZhu : ∀ (G : Graph) (k : Nat), colourable G k →
    choosable G (max k ((G.order+k+1)/3))
  kiersteadSalmonWang : ∀ k : Nat, 0 < k → choosable (fourPartite k) ((3*k)/2)
  paletteSplit : ∀ (n : Nat) (p : Fin n → Rat), ((List.finRange n).map p).sum = 1 →
    (∀ i, 0 ≤ p i) → ∀ ε : Rat, 0 < ε → ∃ D₀ : Nat, ∀ D ≥ D₀, ∀ lists : List (List Nat),
      lists.length ≤ D → (∀ L ∈ lists, L.Nodup ∧ L.length ≤ 2*D) →
      ∃ group : Nat → Fin n, ∀ L ∈ lists, ∀ i : Fin n,
        p i*L.length-ε*D ≤ ((L.countP (fun c => group c == i) : Nat) : Rat)
  appendixC : ∀ fs : List Column, (∀ f ∈ fs, validOffer f) →
    ∀ η : Rat, 0 < η → ∃ D₀ : Nat, ∀ (G : Graph) (D : Nat) (b : Rat), D₀ ≤ D →
      (∀ v ∈ verts G, (neighbors G v).length = D) → 0 ≤ b → b ≤ 1 →
      initialBound G D fs b → colourable G (((1-b+η)*D).floor.toNat)

def TheoremA :=
  ∃ D₀ : Nat, ∀ G : Graph, D₀ ≤ delta G →
    colourable G ((209*(delta G+1)+41*omegaG G+249)/250)

def TheoremB (s b : Rat) :=
  ∀ η : Rat, 0 < η → ∃ D₀ : Nat, ∀ G : Graph, D₀ ≤ delta G → sparse G s →
    colourable G (((1-b+η)*(delta G:Rat)).floor.toNat)
end
end Reed.Transfer
