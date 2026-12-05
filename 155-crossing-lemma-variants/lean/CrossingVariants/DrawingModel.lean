import CrossingVariants.TraceCounting
import CrossingVariants.Models
namespace CrossingVariants

/-- A finite simple drawing specified by its labelled edges, their endpoint
sets and the symmetric relation on crossing pairs. Each pair crosses at most
once. Realizability of this incidence data in the plane is external. -/
structure DrawingPresentation where
  dimension : Nat
  edges : List Nat
  distinct : edges.Nodup
  endpoints : Nat → Mask dimension
  two : ∀ i ∈ edges, size dimension (endpoints i) = 2
  simple : ∀ i ∈ edges, ∀ j ∈ edges, endpoints i = endpoints j → i = j
  crosses : Nat → Nat → Bool
  loopless : ∀ i, crosses i i = false
  symmetric : ∀ i j, crosses i j = crosses j i
  foreign : ∀ i ∈ edges, ∀ j ∈ edges, crosses i j = true → disjoint dimension (endpoints i) (endpoints j)

def DrawingPresentation.vertices (P : DrawingPresentation) := singletonMasks P.dimension

def DrawingPresentation.cylinders (P : DrawingPresentation) : SimpleDrawingModel P.dimension where
  vertices := P.vertices
  edges := P.edges.map P.endpoints
  crossings := (crossPairs P.crosses P.edges).map (pointSupport P.endpoints)
  vertexSize := by intro w hw; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw; exact one_mask_size _ i
  edgeSize := by intro w hw; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw; exact P.two i hi
  crossingSize := by
    intro w hw; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
    obtain ⟨a,b,r⟩ := pair_mem hc
    unfold pointSupport; rw [size_disjoint_join _ _ _ (P.foreign _ a _ b r),P.two _ a,P.two _ b]

theorem DrawingPresentation.vertex_length (P : DrawingPresentation) : P.vertices.length = P.dimension := by
  simp [DrawingPresentation.vertices,singletonMasks]

/-- Every member has the indicated finite representation. Deleting vertices
and arbitrary edges yields another member with the ordinary combinatorial
counts. This is the only closure requirement for all probability arguments. -/
structure DrawingSemantics (S : DrawingClass) where
  presentation : ∀ {n m X}, S n m X → DrawingPresentation
  vertexCount : ∀ {n m X} (d : S n m X), ((presentation d).dimension : Q) = n
  edgeCount : ∀ {n m X} (d : S n m X), ((presentation d).edges.length : Q) = m
  crossingCount : ∀ {n m X} (d : S n m X), let P := presentation d
    numberX P.crosses P.edges = X
  restriction : ∀ {n m X} (d : S n m X), let P := presentation d
    ∀ (s : Mask P.dimension) (ys : List Nat), ys.Nodup → (∀ e ∈ ys, e ∈ activeEdges P.endpoints s P.edges) →
      S (observed P.vertices s) ys.length (numberX P.crosses ys)

def replayLine (l : Line) (r : Nat) (c p : Q) : Line :=
  ⟨l.a/p^2+((r : Q)-l.a)*p^(2*r-2),l.b/p^3+c*((r : Q)-l.a)*p^(2*r-2)⟩

namespace DrawingSemantics

def sampling {S} (F : DrawingSemantics S) : VertexRestriction S where
  chart d := by
    let P := F.presentation d
    exact ⟨P.dimension,P.cylinders,by change (P.vertices.length : Q) = _; rw [P.vertex_length]; exact F.vertexCount d,
      by change ((P.edges.map P.endpoints).length : Q) = _; rw [List.length_map]; exact F.edgeCount d,
      by change (((crossPairs P.crosses P.edges).map _).length : Q) = _; rw [List.length_map]; exact F.crossingCount d⟩
  induced d := by
    let P := F.presentation d
    dsimp only
    intro s
    change S (observed P.vertices s) (observed (P.edges.map P.endpoints) s)
      (observed ((crossPairs P.crosses P.edges).map (pointSupport P.endpoints)) s)
    rw [observed_map,observed_points]
    exact F.restriction d s _ (P.distinct.filter _) (fun _ h => h)

def orderingChart (P : DrawingPresentation) : OrderingChart P.dimension :=
  ⟨P.edges,P.distinct,P.endpoints,P.two,P.crosses,P.loopless,P.foreign,P.vertices,P.cylinders.vertexSize⟩

def DegreeCap {S} (F : DrawingSemantics S) (r : Nat) (c : Q) := ∀ {n m X} (d : S n m X),
  let P := F.presentation d
  ∀ ys : List Nat, ys.Nodup → (∀ i ∈ ys, i ∈ P.edges) →
    (∀ i ∈ ys, (ys.filter (P.crosses i)).length < r) → (ys.length : Q) ≤ c*n

theorem marked {S l c p} {r : Nat} (hr : 1 ≤ r) (F : DrawingSemantics S) (line : Valid S l) (cap : F.DegreeCap r c)
    (hp : 0 < p) (hu : p ≤ 1) (ha : l.a ≤ r) : Valid S (replayLine l r c p) := by
  intro n m X d
  let P := F.presentation d
  obtain ⟨tail,T⟩ := peel r P.crosses P.loopless P.edges
  let active := activeEdges P.endpoints
  let witnesses := T.witnesses P.endpoints
  have perm := T.order_perm
  have nd := perm.nodup_iff.mpr P.distinct
  have subTail {R : Nat → Nat → Bool} {as' bs : List Nat} (t : PeelTrace r R as' bs) : bs.Sublist t.order := by
    induction t with
    | stop => exact .refl _
    | remove e _ _ _ _ _ ih => exact .cons e ih
  have tailSub := subTail T
  have low := cap d tail (nd.sublist tailSub) (fun i hi => perm.mem_iff.mp (tailSub.subset hi)) (peel_low T)
  have eql := T.length_partition P.endpoints
  have el : (witnesses.length : Q)+(tail.length : Q) = P.edges.length := by exact_mod_cast eql
  have vn : (P.cylinders.vertices.length : Q) = n := by
    change (P.vertices.length : Q) = n; rw [P.vertex_length]; exact F.vertexCount d
  have em : (P.cylinders.edges.length : Q) = m := by
    change ((P.edges.map P.endpoints).length : Q) = m; rw [List.length_map]; exact F.edgeCount d
  have cr : (P.cylinders.crossings.length : Q) = X := by
    change (((crossPairs P.crosses P.edges).map _).length : Q) = X; rw [List.length_map]; exact F.crossingCount d
  have res (s : Mask P.dimension) : S (observed P.vertices s) (T.after P.endpoints s).length (numberX P.crosses (T.after P.endpoints s)) := by
    have sub := T.after_sublist P.endpoints s
    have pp := perm.filter (fun i => survives P.dimension (P.endpoints i) s)
    exact F.restriction d s _ ((nd.filter _).sublist sub) (fun i hi => pp.mem_iff.mp (sub.subset hi))
  have counts (s : Mask P.dimension) :
      observed P.cylinders.edges s = ((T.after P.endpoints s).length : Q)+observed witnesses s ∧
      numberX P.crosses (T.after P.endpoints s)+(r : Q)*observed witnesses s ≤ observed P.cylinders.crossings s := by
    have H := T.counts P.endpoints s
    have pp := perm.filter (fun i => survives P.dimension (P.endpoints i) s)
    change (active s T.order).Perm (active s P.edges) at pp
    change ((active s T.order).length : Q) = _ ∧ _ ≤ numberX P.crosses (active s T.order) at H
    rw [pp.length_eq,numberX_perm pp P.symmetric] at H
    change observed (P.edges.map _) s = _ ∧ _ ≤ observed ((crossPairs P.crosses P.edges).map _) s
    rw [observed_map,observed_points]; exact H
  have result := replay_moments (D := P.cylinders) (b := l.b) (c := c) hr witnesses (T.witness_size P.endpoints P.two)
    hp hu ha (by rw [vn,em]; have := F.edgeCount d; change (P.edges.length : Q) = m at this; grind)
    (fun s => numberX P.crosses (T.after P.endpoints s)) (by
      intro s; rw [(counts s).1]
      have h := line (res s); change l.a*(_ + _ - _)-l.b*observed P.vertices s ≤ _
      grind)
    (by intro s; have := (counts s).2; grind)
  rw [vn,em,cr] at result; exact result
end DrawingSemantics
end CrossingVariants
