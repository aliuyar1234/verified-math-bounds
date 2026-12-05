import ShortestCycleCover.GeneralFactors

namespace ShortestCycleCover.Graph

theorem untouched_rep {G : Graph} (F : G.Mask) (v : G.Vertex) (missing : G.degree F v=0) (w : G.Vertex) :
    G.representative F w=v ↔ w=v := by
  let S := fun u => decide (u=v)
  have closed (e : G.Edge) (he : F e=true) : G.cut S e=false := by
    have pos := G.degree_hits_end he
    have t : G.tail e≠v := fun h => by rw [h,missing] at pos; omega
    have h : G.head e≠v := fun h => by rw [h,missing] at pos; omega
    simp [cut,S,t,h]
  have eq := G.representative_closed F w S closed
  exact ⟨fun h => by rw [h] at eq; exact of_decide_eq_true (by simpa [S] using eq.symm),
    fun h => by rw [h] at eq ⊢; exact of_decide_eq_true (by simpa [S] using eq)⟩

theorem untouched_degree {G : Graph} (F : G.Mask) (v : G.Vertex) (missing : G.degree F v=0) :
    (G.collapse F).wholeDegree v=G.wholeDegree v := by
  unfold wholeDegree degree
  apply nsum_congr; intro e _
  simp only [collapse,↓reduceIte,untouched_rep F v missing]

theorem two_edge_thread (Q : Graph) (v : Q.Vertex) (deg : Q.wholeDegree v=2) (defaultEdge : Q.Edge) :
    ∃ a : Q.Edge, ∀ e, Q.endParity v e=true → Q.AlongThread e a := by
  let star := Q.edges.filter (Q.endParity v)
  have le : star.length ≤ Q.wholeDegree v := by
    unfold star; rw [← nsum_bool]
    apply nsum_mono; intro e _
    unfold endParity cut; by_cases a : Q.tail e=v <;> by_cases b : Q.head e=v <;> simp [a,b]
  have par := Q.degree_parity (fun _ => true) v
  have count := parity_count Q.edges (Q.endParity v)
  rw [nsum_bool] at count
  have even : star.length%2=0 := by
    change Q.wholeDegree v%2=_ at par; rw [deg] at par
    simp only [Bool.true_and] at par
    change _ = star.length%2 at count
    exact count.symm.trans par.symm
  have unique : star.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have hit (e : Q.Edge) : e ∈ star ↔ Q.endParity v e=true := by simp [star]
  cases hs : star with
  | nil => exact ⟨defaultEdge,fun e he => False.elim (by have := (hit e).mpr he; simp [hs] at this)⟩
  | cons a xs =>
    cases xs with
    | nil => simp [hs] at even
    | cons b ys =>
      have empty : ys=[] := by apply List.eq_nil_of_length_eq_zero; rw [hs,deg] at le; simp only [List.length_cons] at le; omega
      subst ys
      have ne : a≠b := by simpa [hs] using unique
      refine ⟨a,?_⟩
      intro e he
      have mem := (hit e).mpr he
      rw [hs] at mem
      rcases List.mem_cons.mp mem with rfl|hb
      · exact .refl _
      · have eb : e=b := by simpa using hb
        subst e; apply AlongThread.adjacent b a v
        intro i
        have hi : Q.endParity v i=true ↔ i=a ∨ i=b := by
          have hi := hit i; rw [hs] at hi; simpa using hi.symm
        by_cases ia : i=a
        · have hv := hi.mpr (Or.inl ia); subst i; simp [hv,Ne.symm ne]
        · by_cases ib : i=b
          · have hv := hi.mpr (Or.inr ib); subst i; simp [hv,ne]
          · have off : Q.endParity v i=false := by
              cases h : Q.endParity v i with
              | false => rfl
              | true => rcases hi.mp h with ha|hb <;> contradiction
            simp [off,Ne.symm ia,Ne.symm ib]

def omittedMask (G : Graph) (F : G.Mask) := fun v => decide (G.degree F v=0)

noncomputable def quotientWithOmissions (G : Graph) (F : G.Mask) (e0 : G.Edge) (selected : 0<G.size F)
    (low : ∀ v, G.degree F v=0 → G.wholeDegree v=2) : QuotientVertices (G.collapse F) := by
  classical
  let Q := G.collapse F
  have incident (v : G.Vertex) (hv : G.omittedMask F v=true) :
      ∃ a : Q.Edge, ∀ e, Q.endParity v e=true → Q.AlongThread e a := by
    have missing : G.degree F v=0 := of_decide_eq_true hv
    exact two_edge_thread Q v ((untouched_degree F v missing).trans (low v missing)) e0
  let repr := fun v => if h : G.omittedMask F v=true then Classical.choose (incident v h) else e0
  let e := Classical.choose ((G.size_positive_iff F).mp selected)
  have he : F e=true := Classical.choose_spec ((G.size_positive_iff F).mp selected)
  let root := G.representative F (G.tail e)
  have pos := (G.degree_hits_end he).1
  refine ⟨G.activeRep F,G.omittedMask F,?_,root,decide_eq_true (G.representative_idem _ _),?_,
    (fun j _ => ⟨decide_eq_true (G.representative_idem F (G.tail j)),decide_eq_true (G.representative_idem F (G.head j))⟩),
    repr,?_⟩
  · intro v h; exact decide_eq_true ((untouched_rep F v (of_decide_eq_true h) v).mpr rfl)
  · apply decide_eq_false; intro miss
    have eq := (untouched_rep F root miss (G.tail e)).mp rfl
    rw [eq,miss] at pos; omega
  · intro v hv; simp only [repr,dite_eq_left hv]; exact Classical.choose_spec (incident v hv)

theorem ear_bound_with_omissions (sz : SongZhuUnit) (ja : Jaeger) (G : Graph) (F : G.Mask)
    (ef : G.Even F) (odd : G.OddFiveAfter F) (pos : 0<G.size F)
    (low : ∀ v, G.degree F v=0 → G.wholeDegree v=2) (C : G.Cover) (short : IsShortest C) :
    6*C.length+5*G.size F+2*(G.vertices.filter (G.omittedMask F)).length+3 ≤ 11*G.m+3*G.n := by
  obtain ⟨es,s,h,budget⟩ := G.ear_decomposition F ef
  obtain ⟨e,_⟩ := (G.size_positive_iff _).mp pos
  let d := (G.vertices.filter (G.omittedMask F)).length
  let count := (G.representatives F).length
  let k := count-d
  have even : G.Even (earUnion es) := h ▸ ef
  have odd' : G.OddFiveAfter (earUnion es) := h ▸ odd
  let verts := quotientWithOmissions G (earUnion es) e (h ▸ pos) (h ▸ low)
  have activeMask : verts.active=G.activeRep F := by
    change G.activeRep (earUnion es)=_; rw [h]
  have omitted : verts.omitted=G.omittedMask F := by
    change G.omittedMask (earUnion es)=_; rw [h]
  have sub : d ≤ count := by
    change (G.vertices.filter _).length ≤ (G.vertices.filter _).length
    simp only [← nsum_bool]; apply nsum_mono; intro v _
    have hv := verts.inside v; rw [activeMask,omitted] at hv
    cases a : G.activeRep F v <;> cases b : G.omittedMask F v <;> simp_all
  have act : (G.vertices.filter verts.active).length=k+d := by rw [activeMask]; change count=count-d+d; omega
  have no : (G.vertices.filter verts.omitted).length=d := by rw [omitted]
  obtain ⟨A,ha⟩ := s.first_cover sz ja even odd'
  obtain ⟨B,hb⟩ := s.forest_cover ja even odd' verts k d act no
  let ls := es.map G.size
  have cost : G.earCost es=(ls.map (· - 1)).sum := by simp [earCost,ls,nsum,List.map_map,Function.comp_def]
  have length : G.size F=ls.sum := h ▸ s.total_length
  have positive : ∀ l ∈ ls, 1 ≤ l := s.positive
  have ec := Ear.ear_count ls positive
  have rs := Ear.sum_residues ls positive
  have rd := Ear.rounding ls positive
  have aa : A.length+ls.sum ≤ 2*G.m+2*(ls.map (fun l => (l-1)/4)).sum := by simpa [ls,List.map_map,Function.comp_def] using ha
  have bb : B.length+3 ≤ G.m+3*k+d+(ls.map (· / 2)).sum := by simpa [ls,List.map_map,Function.comp_def] using hb
  have ac := short A; have bc := short B
  change count+G.earCost es ≤ G.n at budget
  change 6*C.length+5*G.size F+2*d+3 ≤ _; dsimp [k] at bb; omega

theorem general_ear_row (ed : Edmonds) (sz : SongZhuUnit) (ja : Jaeger) (G : Graph) (br : G.Bridgeless)
    (minTwo : ∀ v, 2 ≤ G.wholeDegree v) (notCircuit : ∃ v, 3 ≤ G.wholeDegree v) :
    let n₂ : Rat := (G.vertices.filter (fun v => decide (G.wholeDegree v=2))).length
    let s := 2*(G.m:Rat)-3*(G.n:Rat)+n₂
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (29*(G.m:Rat)+n₂)/18-s/6-1/2 := by
  obtain ⟨H,D,factor,valid,_,fmean,dmean⟩ := factors_with_omissions ed G br minTwo
  obtain ⟨M,hm⟩ := D.nonempty
  obtain ⟨ef,odd,_⟩ := valid M hm
  obtain ⟨q,nz⟩ := exterior_flow ja G _ odd
  obtain ⟨C,shortest⟩ := shortest_exists (coverA _ ef q nz)
  have each (M : H.Mask) (hm : M ∈ D.outcomes) :
      (6*(C.length:Rat)+3)+5*(G.size (factor M):Rat)+
      2*((G.vertices.filter (fun v => decide (G.degree (factor M) v=0))).length:Rat) ≤ 11*(G.m:Rat)+3*(G.n:Rat) := by
    obtain ⟨even,ok,spans⟩ := valid M hm
    obtain ⟨w,high⟩ := notCircuit
    have hw := spans w high
    obtain ⟨e,he,_⟩ := incident_exists _ w (by omega : 0<G.degree (factor M) w)
    have low (v : G.Vertex) (zero : G.degree (factor M) v=0) : G.wholeDegree v=2 := by
      by_cases high : 3 ≤ G.wholeDegree v
      · have := spans v high; omega
      · have := minTwo v; omega
    have h := ear_bound_with_omissions sz ja G _ even ok ((G.size_positive_iff _).mpr ⟨e,he⟩) low C shortest
    have r : 6*(C.length:Rat)+5*(G.size (factor M):Rat)+2*((G.vertices.filter (G.omittedMask (factor M))).length:Rat)+3 ≤
        11*(G.m:Rat)+3*(G.n:Rat) := by exact_mod_cast h
    unfold omittedMask at r; grind
  have avg := D.mono each
  simp only [Distribution.add,Distribution.scale,Distribution.const,fmean,dmean] at avg
  exact ⟨C,shortest,by grind⟩

end ShortestCycleCover.Graph
