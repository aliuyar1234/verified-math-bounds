import CrossingVariants.FairCut
import CrossingVariants.Pruning
namespace CrossingVariants

/-- Renumber exactly the retained vertices in their original order. -/
def compress : (n : Nat) → (s : Mask n) → Mask n → Mask (size n s)
  | 0, _, _ => ()
  | n+1, (false,s), (_,w) => compress n s w
  | n+1, (true,s), (a,w) => (a,compress n s w)

theorem compress_size (n) (s w : Mask n) (h : survives n w s = true) :
    size _ (compress n s w) = size n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,s⟩ := s
    simp only [survives,Bool.and_eq_true] at h
    cases b <;> cases a <;> simp [size,compress,ih s w h.2] at * <;> grind

theorem compress_inj (n) (s w v : Mask n) (hw : survives n w s = true)
    (hv : survives n v s = true) (eq : compress n s w = compress n s v) : w = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,v⟩ := v; obtain ⟨c,s⟩ := s
    simp only [survives,Bool.and_eq_true] at hw hv
    cases c
    · have h := ih s w v hw.2 hv.2 eq
      cases a <;> cases b <;> simp_all <;> rfl
    · change (a,compress n s w) = (b,compress n s v) at eq
      obtain ⟨rfl,ht⟩ := Prod.mk.inj eq
      rw [ih s w v hw.2 hv.2 ht]

theorem compress_disjoint (n) (s w v : Mask n) (h : disjoint n w v) :
    disjoint _ (compress n s w) (compress n s v) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,v⟩ := v; obtain ⟨c,s⟩ := s
    cases c
    · exact ih s w v h.2
    · exact ⟨h.1,ih s w v h.2⟩

def restrictDrawing (P : DrawingPresentation) (s : Mask P.dimension) (ys : List Nat)
    (nd : ys.Nodup) (sub : ∀ i ∈ ys, i ∈ activeEdges P.endpoints s P.edges) : DrawingPresentation where
  dimension := size _ s
  edges := ys
  distinct := nd
  endpoints e := compress _ s (P.endpoints e)
  two e h := (compress_size _ _ _ (List.mem_filter.mp (sub e h)).2).trans (P.two _ (List.mem_filter.mp (sub e h)).1)
  simple i hi j hj eq := P.simple _ (List.mem_filter.mp (sub i hi)).1 _ (List.mem_filter.mp (sub j hj)).1
    (compress_inj _ _ _ _ (List.mem_filter.mp (sub i hi)).2 (List.mem_filter.mp (sub j hj)).2 eq)
  crosses := P.crosses
  symmetric := P.symmetric
  loopless := P.loopless
  foreign i hi j hj rel := compress_disjoint _ _ _ _
    (P.foreign _ (List.mem_filter.mp (sub i hi)).1 _ (List.mem_filter.mp (sub j hj)).1 rel)

def Hereditary (family : DrawingPresentation → Prop) :=
  ∀ P, family P → ∀ s ys nd sub, family (restrictDrawing P s ys nd sub)

def CountsOf (family : DrawingPresentation → Prop) : DrawingClass := fun n m X =>
  ∃ P, family P ∧ (P.dimension : Q) = n ∧ (P.edges.length : Q) = m ∧ numberX P.crosses P.edges = X

noncomputable def hereditary_semantics {family} (closed : Hereditary family) : DrawingSemantics (CountsOf family) where
  presentation d := Classical.choose d
  vertexCount d := (Classical.choose_spec d).2.1
  edgeCount d := (Classical.choose_spec d).2.2.1
  crossingCount d := (Classical.choose_spec d).2.2.2
  restriction d := by
    let P := Classical.choose d
    dsimp only
    intro s ys nd sub
    refine ⟨restrictDrawing P s ys nd sub,closed P (Classical.choose_spec d).1 s ys nd sub,?_,rfl,rfl⟩
    exact (observed_vertices s).symm

def edgeCut (P : DrawingPresentation) (s : Mask P.dimension) : DrawingPresentation where
  dimension := P.dimension
  edges := P.edges.filter fun e => cutBit _ (P.endpoints e) s
  distinct := P.distinct.filter _
  endpoints := P.endpoints
  two e h := P.two e (List.mem_filter.mp h).1
  simple i hi j hj := P.simple i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1
  crosses := P.crosses
  symmetric := P.symmetric
  loopless := P.loopless
  foreign i hi j hj := P.foreign i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1

def IsBipartite (P : DrawingPresentation) := ∃ color : Mask P.dimension,
  ∀ e ∈ P.edges, cutBit _ (P.endpoints e) color = true

theorem edgeCut_bipartite (P : DrawingPresentation) (s : Mask P.dimension) : IsBipartite (edgeCut P s) :=
  ⟨s,fun _ h => (List.mem_filter.mp h).2⟩

theorem compress_cut (n) (s w color : Mask n) (hw : survives n w s = true) :
    cutBit _ (compress n s w) (compress n s color) = cutBit n w color := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,s⟩ := s; obtain ⟨c,color⟩ := color
    simp only [survives,Bool.and_eq_true] at hw
    cases b <;> cases a <;> cases c <;> simp [size,compress,cutBit,ih s w color hw.2] at * <;> grind

def bipartiteFamily (family : DrawingPresentation → Prop) (P : DrawingPresentation) :=
  family P ∧ IsBipartite P

theorem bipartite_hereditary {family} (closed : Hereditary family) : Hereditary (bipartiteFamily family) := by
  intro P h s ys nd sub
  obtain ⟨mem,color,hcolor⟩ := h
  refine ⟨closed P mem s ys nd sub,compress _ s color,?_⟩
  intro e he
  exact (compress_cut _ _ _ _ (List.mem_filter.mp (sub e he)).2).trans (hcolor e (List.mem_filter.mp (sub e he)).1)

def allVertices : (n : Nat) → Mask n
  | 0 => ()
  | n+1 => (true,allVertices n)

theorem survives_all (n) (w : Mask n) : survives n w (allVertices n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨a,w⟩ := w; simp [survives,allVertices,ih]

theorem size_all (n) : size n (allVertices n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [size,allVertices,ih]

theorem canonical_cuts {family} (closed : Hereditary family) :
    BipartiteCuts (hereditary_semantics closed) (CountsOf (bipartiteFamily family)) := by
  intro n m X mem P color
  let ys := (edgeCut P color).edges
  let s := allVertices P.dimension
  have sub (e) (he : e ∈ ys) : e ∈ activeEdges P.endpoints s P.edges := by
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp he).1,survives_all ..⟩
  have hP : family P := (Classical.choose_spec mem).1
  let Q' := restrictDrawing P s ys (edgeCut P color).distinct sub
  refine ⟨Q',⟨closed P hP s ys _ sub,compress _ s color,?_⟩,?_,rfl,rfl⟩
  · intro e he
    exact (compress_cut _ _ _ _ (survives_all ..)).trans (List.mem_filter.mp (show e ∈ ys from he)).2
  · change (size _ (allVertices _) : Q) = n; rw [size_all]
    exact (Classical.choose_spec mem).2.1

end CrossingVariants
