import ShortestCycleCover.OwnedPentagons

namespace ShortestCycleCover.Graph

def DummyOwnership.marked {H : Graph} {D : H.Mask} (o : DummyOwnership H D) (ns : List H.Mask) : H.Mask :=
  fun e => ns.any (fun P => o.leaves P e)

theorem DummyOwnership.marked_size {H : Graph} {D : H.Mask} (o : DummyOwnership H D) (c : H.Cubic)
    (ns : List H.Mask) (nd : ns.Nodup) (valid : ∀ P ∈ ns,H.IsolatedPentagon P) :
    H.size (o.marked ns)=nsum ns (fun P => H.size (o.leaves P)) := by
  unfold size; simp only [← nsum_bool]; rw [nsum_swap ns H.edges]; apply nsum_congr; intro e _
  apply disjoint_any ns nd; intro p hp q hq ne chosen
  obtain ⟨ass,_⟩ := (Bool.and_eq_true _ _).mp chosen
  obtain ⟨_,atP⟩ := (Bool.and_eq_true _ _).mp ass
  have off := isolated_vertices c (valid p hp) (valid q hq) ne (o.child e) atP
  simp [leaves,assigned,off]

theorem FactorQuotient.part_vertices {H : Graph} {F : H.Mask} (z : FactorQuotient H F)
    (reg : ∀ v,H.degree F v=2) (i : Fin z.n) (v : H.Vertex) : H.verticesOf (z.part i) v=decide (z.atVertex v=i) := by
  by_cases eq : z.atVertex v=i <;> simp [verticesOf,z.part_degree,reg,eq]

theorem FactorQuotient.matching_degree {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (M : H.Mask)
    (perfect : H.Matching M) (i : Fin z.n) :
    z.graph.degree M i=(H.vertices.filter (fun v => decide (z.atVertex v=i))).length := by
  let S := fun v => decide (z.atVertex v=i)
  have cut := regular_cut perfect S
  have h : z.graph.degree M i=2*H.internal M S+H.crossing M S := by
    unfold degree internal crossing size; simp only [← nsum_bool,← nsum_scale,← nsum_add]
    change nsum H.edges _=nsum H.edges _
    apply nsum_congr; intro e _
    change (if M e then (S (H.tail e)).toNat+(S (H.head e)).toNat else 0)=_
    unfold Graph.cut; cases M e <;> cases S (H.tail e) <;> cases S (H.head e) <;> rfl
  change _=(H.vertices.filter S).length; omega

theorem degree_submask {H : Graph} {a b : H.Mask} (sub : Submask a b) (v : H.Vertex) : H.degree a v≤H.degree b v := by
  unfold degree; apply nsum_mono; intro i _; have h := sub i
  cases ae : a i <;> cases be : b i <;> simp_all

noncomputable def selectedNode {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (ns : List H.Mask) : Fin z.n → Bool := by
  classical
  exact fun v => decide (z.part v ∈ ns)

theorem selected_node_iff {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (ns : List H.Mask) (i : Fin z.n) :
    selectedNode z ns i=true ↔ z.part i ∈ ns := by classical simp [selectedNode]

theorem DummyOwnership.marked_geometry {H : Graph} {D M : H.Mask} (o : DummyOwnership H D)
    (c : H.Cubic) (matching : H.Matching M) (z : FactorQuotient H (complement M))
    (reg : ∀ v,H.degree (complement M) v=2) (ns : List H.Mask) (valid : ∀ P ∈ ns,H.IsFactorPentagon (complement M) P) :
    let T := o.marked ns
    let sel := selectedNode z ns
    Submask T D ∧ (∀ e,T e=true → z.graph.tail e≠z.graph.head e) ∧
      (∀ e,T e=true → sel (z.graph.tail e)=true ∨ sel (z.graph.head e)=true) ∧
      (∀ v,sel v=true → z.graph.degree T v≤5) := by
  let T := o.marked ns
  let sel := selectedNode z ns
  have info (e : H.Edge) (he : T e=true) : D e=true ∧ M e=true ∧
      ∃ i, sel i=true ∧ ((z.atVertex (H.tail e)=i ∧ z.atVertex (H.head e)≠i) ∨
        (z.atVertex (H.tail e)≠i ∧ z.atVertex (H.head e)=i)) := by
    obtain ⟨P,hP,on⟩ := List.any_eq_true.mp he
    have vp := valid P hP
    obtain ⟨assigned,cut⟩ := (Bool.and_eq_true _ _).mp on
    have d := ((Bool.and_eq_true _ _).mp assigned).1
    have choose : selects P M=true := (selects_iff ..).mpr (fun i hi => by
      have h := vp.2 i hi; simpa [complement] using h)
    have matchEdge := selected_cut c matching vp.1.1.1 choose e cut
    obtain ⟨i,eq⟩ := z.identify reg vp.1.1.1 vp.2
    have selected : sel i=true := (selected_node_iff z ns _).mpr (eq ▸ hP)
    change H.cut (H.verticesOf P) e=true at cut
    rw [eq] at cut; simp only [Graph.cut,z.part_vertices reg] at cut
    refine ⟨d,matchEdge,i,selected,?_⟩
    by_cases t : z.atVertex (H.tail e)=i <;> by_cases h : z.atVertex (H.head e)=i <;> simp_all
  refine ⟨fun e h => (info e h).1,?_,?_,?_⟩
  · intro e he; obtain ⟨i,_,pts⟩ := (info e he).2.2
    change z.atVertex (H.tail e)≠z.atVertex (H.head e); rcases pts with a|b <;> grind
  · intro e he; obtain ⟨i,h,pts⟩ := (info e he).2.2
    change sel (z.atVertex (H.tail e))=true ∨ sel (z.atVertex (H.head e))=true
    rcases pts with a|b <;> grind
  · intro v hv; have member := (selected_node_iff z ns v).mp hv
    have pent := (valid _ member).1.1
    have order := (H.circuit_order _ pent.1).trans pent.2
    rw [funext (z.part_vertices reg v)] at order
    have sub : Submask (G:=z.graph) T M := fun e he => (info e he).2.1
    exact Nat.le_trans (degree_submask sub v) (Nat.le_of_eq ((z.matching_degree M matching _).trans order))

end ShortestCycleCover.Graph
