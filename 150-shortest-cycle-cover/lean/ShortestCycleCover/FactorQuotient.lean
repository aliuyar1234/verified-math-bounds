import ShortestCycleCover.CircuitContraction

namespace ShortestCycleCover.Graph

/-- A quotient with exactly one vertex per component of a factor. Each
    original edge retains its ID. Interior factor edges become loops. -/
structure FactorQuotient (H : Graph) (F : H.Mask) where
  n : Nat
  atVertex : H.Vertex → Fin n
  onto : ∀ i, ∃ v, atVertex v=i
  same : ∀ e, F e=true → atVertex (H.tail e)=atVertex (H.head e)
  closed : ∀ S, (∀ e, F e=true → H.cut S e=false) → ∃ U : Fin n → Bool, ∀ v, U (atVertex v)=S v

theorem factor_quotient_with_order (H : Graph) (F : H.Mask) :
    ∃ z : FactorQuotient H F, z.n=(H.representatives F).length := by
  let vs := H.representatives F
  have member (v : H.Vertex) : H.representative F v ∈ vs :=
    List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (H.representative_idem _ _)⟩
  let index := fun v : H.Vertex => (⟨vs.idxOf (H.representative F v),List.idxOf_lt_length_of_mem (member v)⟩ : Fin vs.length)
  have get (v : H.Vertex) : vs.get (index v)=H.representative F v := List.getElem_idxOf _
  have onto (i : Fin vs.length) : ∃ v, index v=i := by
    refine ⟨vs.get i,?_⟩
    have inList := List.getElem_mem (l:=vs) (n:=i.val) i.isLt
    have fix : H.representative F (vs.get i)=vs.get i := of_decide_eq_true (List.mem_filter.mp inList).2
    have nd : vs.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
    apply Fin.ext; change vs.idxOf (H.representative F (vs.get i))=i.val
    rw [fix]; exact nd.idxOf_getElem _ _
  refine ⟨⟨vs.length,index,onto,?_,?_⟩,rfl⟩
  · intro e he; apply Fin.ext; change vs.idxOf _=vs.idxOf _
    rw [H.representative_edge F e he]
  · intro S closed
    exact ⟨fun i => S (vs.get i),fun v => (congrArg S (get v)).trans (H.representative_closed F v S closed)⟩

theorem factor_quotient (H : Graph) (F : H.Mask) : Nonempty (FactorQuotient H F) := by
  obtain ⟨z,_⟩ := factor_quotient_with_order H F; exact ⟨z⟩

abbrev FactorQuotient.graph {H : Graph} {F : H.Mask} (z : FactorQuotient H F) : Graph :=
  ⟨z.n,H.m,fun e => z.atVertex (H.tail e),fun e => z.atVertex (H.head e)⟩

def FactorQuotient.part {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (i : Fin z.n) : H.Mask :=
  fun e => F e && decide (z.atVertex (H.tail e)=i)

theorem FactorQuotient.part_degree {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (i : Fin z.n) (v : H.Vertex) :
    H.degree (z.part i) v=if z.atVertex v=i then H.degree F v else 0 := by
  by_cases inside : z.atVertex v=i
  · rw [ite_eq_left inside]; unfold degree; apply nsum_congr; intro e _
    cases use : F e with
    | false => simp [part,use]
    | true =>
      have same := z.same e use
      by_cases endpt : H.tail e=v ∨ H.head e=v
      · have idx : z.atVertex (H.tail e)=i := by rcases endpt with l|r <;> grind
        simp [part,use,idx]
      · simp at endpt; simp [endpt]
  · rw [ite_eq_right inside]; apply nsum_zero; intro e _
    cases used : z.part i e with
    | false => simp
    | true =>
      have ⟨inF,j⟩ := (Bool.and_eq_true _ _).mp used
      have idx : z.atVertex (H.tail e)=i := of_decide_eq_true j
      have same := z.same e inF
      have l : H.tail e≠v := by grind
      have r : H.head e≠v := by grind
      simp [l,r]

theorem FactorQuotient.circuit {H : Graph} {F : H.Mask} (z : FactorQuotient H F)
    (degree : ∀ v, H.degree F v=2) (i : Fin z.n) : H.Circuit (z.part i) := by
  obtain ⟨v,atv⟩ := z.onto i
  have dv : H.degree (z.part i) v=2 := by simp [z.part_degree,degree,atv]
  obtain ⟨e,he,_⟩ := incident_exists (z.part i) v (by omega)
  refine ⟨(H.size_positive_iff _).mpr ⟨e,he⟩,fun w => ?_,?_⟩
  · by_cases j : z.atVertex w=i <;> simp [z.part_degree,degree,j]
  · intro S no
    let B := fun w => decide (z.atVertex w=i) && S w
    have closed (a : H.Edge) (ha : F a=true) : H.cut B a=false := by
      have same := z.same a ha
      by_cases inside : z.atVertex (H.tail a)=i
      · have cut := no a (by simp [part,ha,inside]); simpa [B,Graph.cut,inside,← same] using cut
      · simp [B,Graph.cut,inside,← same]
    obtain ⟨U,constant⟩ := z.closed B closed
    have value (w : H.Vertex) (two : H.degree (z.part i) w=2) : S w=U i := by
      have idx : z.atVertex w=i := by by_cases k : z.atVertex w=i <;> simp_all [z.part_degree]
      have h := constant w; simpa [B,idx] using h.symm
    cases off : U i with
    | false => exact Or.inr (fun w h => (value w h).trans off)
    | true => exact Or.inl (fun w h => (value w h).trans off)

theorem FactorQuotient.identify {H : Graph} {F P : H.Mask} (z : FactorQuotient H F)
    (degree : ∀ v, H.degree F v=2) (circ : H.Circuit P) (within : Submask P F) :
    ∃ i, P=z.part i := by
  obtain ⟨e,he⟩ := (H.size_positive_iff _).mp circ.1
  let i := z.atVertex (H.tail e)
  let S := fun v => decide (z.atVertex v=i)
  have closed (a : H.Edge) (ha : P a=true) : H.cut S a=false := by simp [S,Graph.cut,z.same a (within a ha)]
  have full : ∀ v, H.degree P v=2 → S v=true := by
    rcases circ.2.2 S closed with yes|no
    · exact yes
    · have hp := (H.degree_hits_end he).1; have opt := circ.2.1 (H.tail e)
      have bad := no (H.tail e) (by omega); simp [S,i] at bad
  have incl : Submask P (z.part i) := by
    intro a ha; have hp := (H.degree_hits_end ha).1; have opt := circ.2.1 (H.tail a)
    exact (Bool.and_eq_true _ _).mpr ⟨within _ ha,full _ (by omega)⟩
  exact ⟨i,circuit_minimal (z.circuit degree i) incl (circuit_even circ) circ.1⟩

theorem FactorQuotient.project {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (g : H.Mask) (eg : H.Even g) :
    z.graph.Even g := by
  apply z.graph.balanced_even; intro S
  exact H.even_balanced g eg (fun v => S (z.atVertex v))

theorem FactorQuotient.lift {H : Graph} {F : H.Mask} (z : FactorQuotient H F) (g : z.graph.Mask) (eg : z.graph.Even g) :
    ∃ h : H.Mask, H.Even h ∧ ∀ e, F e=false → h e=g e := by
  apply H.binary_lift F g
  intro S closed
  obtain ⟨U,eq⟩ := z.closed S closed
  have cuts : H.cut S=z.graph.cut U := by funext e; change (S _ ^^ S _)=(U (z.atVertex _) ^^ U (z.atVertex _)); rw [eq,eq]
  have ok := z.graph.even_balanced g eg U
  change H.size (fun e => g e && H.cut S e)%2=0; rw [cuts]; exact ok

end ShortestCycleCover.Graph
