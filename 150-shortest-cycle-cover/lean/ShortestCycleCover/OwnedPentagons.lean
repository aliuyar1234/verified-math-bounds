import ShortestCycleCover.CyclicCuts
import ShortestCycleCover.PentagonIncidence
import ShortestCycleCover.ExpansionCore
import ShortestCycleCover.FactorQuotient

namespace ShortestCycleCover.Graph

structure DummyOwnership (H : Graph) (D : H.Mask) where
  child : H.Edge → H.Vertex
  endpoint : ∀ e,D e=true → child e=H.tail e ∨ child e=H.head e
  unique : ∀ e f,D e=true → D f=true → child e=child f → e=f

theorem dummy_ownership {H : Graph} (D : H.Mask) (forest : H.Forest D) : Nonempty (DummyOwnership H D) := by
  obtain ⟨child,en,inj⟩ := forest_owners H D forest; exact ⟨⟨child,en,inj⟩⟩

def DummyOwnership.assigned {H : Graph} {D : H.Mask} (o : DummyOwnership H D) (P : H.Mask) : H.Mask :=
  fun e => D e && H.verticesOf P (o.child e)

def DummyOwnership.internal {H : Graph} {D : H.Mask} (o : DummyOwnership H D) (P : H.Mask) : H.Mask :=
  fun e => o.assigned P e && !H.cut (H.verticesOf P) e

def DummyOwnership.leaves {H : Graph} {D : H.Mask} (o : DummyOwnership H D) (P : H.Mask) : H.Mask :=
  fun e => o.assigned P e && H.cut (H.verticesOf P) e

theorem DummyOwnership.count {H : Graph} {D : H.Mask} (o : DummyOwnership H D) (E : H.Mask) (V : H.Vertex → Bool)
    (sub : Submask E D) (inside : ∀ e,E e=true → V (o.child e)=true) :
    H.size E≤(H.vertices.filter V).length := by
  let es := H.edges.filter E
  have nd : (es.map o.child).Nodup := by
    apply List.pairwise_map.mpr; apply List.Pairwise.imp_of_mem _ (List.filter_sublist.nodup (List.nodup_finRange _))
    intro e f he hf ne same; exact ne (o.unique e f (sub e (List.mem_filter.mp he).2) (sub f (List.mem_filter.mp hf).2) same)
  have size := nd.length_le_of_subset (l₂:=H.vertices.filter V) (by
    intro v hv; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    exact List.mem_filter.mpr ⟨List.mem_finRange _,inside _ (List.mem_filter.mp he).2⟩)
  change es.length≤_; simpa only [List.length_map] using size

theorem DummyOwnership.split {H : Graph} {D : H.Mask} (o : DummyOwnership H D) (P : H.Mask) :
    H.size (o.internal P)+H.size (o.leaves P)=H.size (o.assigned P) := by
  unfold size; simp only [← nsum_bool,← nsum_add]; apply nsum_congr; intro e _
  unfold internal leaves; cases o.assigned P e <;> cases H.cut (H.verticesOf P) e <;> rfl

theorem DummyOwnership.five {H : Graph} {D : H.Mask} (o : DummyOwnership H D) {P : H.Mask} (pent : H.Pentagon P) :
    H.size (o.internal P)+H.size (o.leaves P)≤5 := by
  rw [o.split]; have bound := o.count (o.assigned P) (H.verticesOf P)
    (fun e he => ((Bool.and_eq_true _ _).mp he).1) (fun e he => ((Bool.and_eq_true _ _).mp he).2)
  simpa [H.circuit_order P pent.1,pent.2] using bound

theorem DummyOwnership.total {H : Graph} {D : H.Mask} (o : DummyOwnership H D) (c : H.Cubic)
    (ps : List H.Mask) (nd : ps.Nodup) (valid : ∀ P ∈ ps,H.IsolatedPentagon P) :
    H.size D≤H.n-5*ps.length+nsum ps (fun P => H.size (o.internal P)+H.size (o.leaves P)) := by
  let A := H.pentagonRegion ps
  let outside := fun e => D e && !A (o.child e)
  have assigned (e : H.Edge) : (D e).toNat=(outside e).toNat+nsum ps (fun P => (o.assigned P e).toNat) := by
    have split := disjoint_any ps nd (fun P => H.verticesOf P (o.child e))
      (fun p hp q hq neq => isolated_vertices c (valid p hp) (valid q hq) neq (o.child e))
    change (A (o.child e)).toNat=_ at split
    cases use : D e with
    | false => simp [outside,assigned,use,nsum_const]
    | true => simp only [outside,assigned,use,Bool.true_and,← split]; cases A (o.child e) <;> rfl
  have sum := nsum_congr H.edges (fun e _ => assigned e)
  rw [nsum_bool,nsum_add,nsum_bool,nsum_swap] at sum
  simp only [nsum_bool] at sum
  have bound := o.count outside (fun v => !A v) (fun _ h => ((Bool.and_eq_true _ _).mp h).1)
    (fun _ h => ((Bool.and_eq_true _ _).mp h).2)
  have order := pentagon_region_size c _ nd valid; change (H.vertices.filter A).length=_ at order
  have split := H.vertex_partition A
  simp only [o.split]
  change H.size D=H.size outside+nsum ps (fun P => H.size (o.assigned P)) at sum
  omega

theorem selected_no_chord {H : Graph} {P M : H.Mask} (c : H.Cubic) (pent : H.Pentagon P) (matching : H.Matching M)
    (odd : H.OddFiveAfter (complement M)) (sel : selects P M=true) (e : H.Edge)
    (l : H.verticesOf P (H.tail e)=true) (r : H.verticesOf P (H.head e)=true) : P e=true := by
  let S := H.verticesOf P
  have cut := cubic_cut c S
  have order := (H.circuit_order P pent.1).trans pent.2
  change (H.vertices.filter S).length=5 at order
  have tight := odd S (by
    intro i hi; cases cross : H.cut S i with
    | false => rfl
    | true => have m := selected_cut c matching pent.1 sel i cross; simp [complement,m] at hi)
  cases gone : P e with
  | true => rfl
  | false =>
    have more : H.size P < H.internal (fun _ => true) S := by
      unfold internal size; simp only [← nsum_bool]
      apply count_strict
      · intro i _; cases h : P i with
        | false => exact Nat.zero_le _
        | true => have ends := H.internal_edges P i h; simp [S,ends]
      · exact ⟨e,List.mem_finRange _,by simp [S,l,r,gone]⟩
    have five := pent.2; omega

theorem DummyOwnership.rim_dummy {H : Graph} {D : H.Mask} (o : DummyOwnership H D) {P M : H.Mask}
    (c : H.Cubic) (pent : H.Pentagon P) (matching : H.Matching M) (odd : H.OddFiveAfter (complement M))
    (sel : selects P M=true) (positive : 0<H.size (o.internal P)) : ∃ e,P e=true ∧ D e=true := by
  obtain ⟨e,he⟩ := (H.size_positive_iff _).mp positive
  obtain ⟨a,nocut⟩ := (Bool.and_eq_true _ _).mp he
  obtain ⟨d,owns⟩ := (Bool.and_eq_true _ _).mp a
  change (! (H.verticesOf P (H.tail e) ^^ H.verticesOf P (H.head e)))=true at nocut
  have child := o.endpoint e d
  have ends : H.verticesOf P (H.tail e)=true ∧ H.verticesOf P (H.head e)=true := by
    cases a : H.verticesOf P (H.tail e) <;> cases b : H.verticesOf P (H.head e) <;> rcases child with h|h <;> simp_all
  exact ⟨e,selected_no_chord c pent matching odd sel e ends.1 ends.2,d⟩

end ShortestCycleCover.Graph
