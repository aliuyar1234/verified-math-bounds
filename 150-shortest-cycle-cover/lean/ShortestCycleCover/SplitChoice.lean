import ShortestCycleCover.Expansion
import ShortestCycleCover.IsolatedPentagons

namespace ShortestCycleCover.Graph

def incident (G : Graph) (v : G.Vertex) (e : G.Edge) := decide (G.tail e=v) || decide (G.head e=v)
def otherEnd (G : Graph) (v : G.Vertex) (e : G.Edge) := if G.tail e=v then G.head e else G.tail e
def incidences (G : Graph) (v : G.Vertex) (e : G.Edge) := (decide (G.tail e=v)).toNat+(decide (G.head e=v)).toNat

theorem incident_exists {G : Graph} (f : G.Mask) (v : G.Vertex) (pos : 0<G.degree f v) :
    ∃ e, f e=true ∧ G.incident v e=true := by
  by_cases yes : ∃ e, f e=true ∧ G.incident v e=true
  · exact yes
  · have z : G.degree f v=0 := by
      apply nsum_zero; intro e _
      cases h : f e with
      | false => rfl
      | true =>
        have bad : ¬ G.incident v e=true := fun he => yes ⟨e,h,he⟩
        simp [incident] at bad
        simp [bad]
    omega

theorem cut_at_incident {G : Graph} (S : G.Vertex → Bool) {v : G.Vertex} {e : G.Edge}
    (h : G.incident v e=true) : G.cut S e=(S v ^^ S (G.otherEnd v e)) := by
  unfold cut otherEnd; simp [incident] at h
  by_cases t : G.tail e=v
  · simp [t]
  · have head := h.resolve_left t; simp [t,head,Bool.xor_comm]

theorem two_points {n : Nat} {e a : Fin n} (distinct : e≠a) (value : Fin n → Nat) :
    nsum (List.finRange n) (fun i => if i=e ∨ i=a then value i else 0)=value e+value a := by
  have separate (i : Fin n) :
      (if i=e ∨ i=a then value i else 0)=(if e=i then value i else 0)+(if a=i then value i else 0) := by
    by_cases h : i=e <;> by_cases k : i=a <;> simp_all [eq_comm]
  simp only [separate,nsum_add,nsum_pick _ (List.nodup_finRange _) e,nsum_pick _ (List.nodup_finRange _) a,
    List.mem_finRange,↓reduceIte]

theorem another_on_cut {G : Graph} (br : G.Bridgeless) (S : G.Vertex → Bool) (e : G.Edge) (he : G.cut S e=true) :
    ∃ a, a≠e ∧ G.cut S a=true := by
  by_cases existsOther : ∃ a, a≠e ∧ G.cut S a=true
  · exact existsOther
  · have only (i : G.Edge) : (G.cut S i).toNat=if e=i then 1 else 0 := by
      by_cases h : e=i
      · subst i; simp [he]
      · cases b : G.cut S i with
        | false => simp [h]
        | true => exact False.elim (existsOther ⟨_,Ne.symm h,b⟩)
    have one : G.size (G.cut S)=1 := by
      unfold size; rw [← nsum_bool]
      simp only [only,nsum_pick _ (List.nodup_finRange _) e,List.mem_finRange,↓reduceIte]
    exact False.elim (br S one)

/-- In a bridgeless graph any nonisolated vertex lies on an even subgraph
    using exactly two of its half-edges. A loop supplies both half-edges. -/
theorem degree_two_witness (G : Graph) (br : G.Bridgeless) (v : G.Vertex)
    (pos : 0<G.degree (fun _ => true) v) : ∃ f : G.Mask, G.Even f ∧ G.degree f v=2 := by
  by_cases loop : ∃ e, G.tail e=v ∧ G.head e=v
  · obtain ⟨e,t,h⟩ := loop
    let f := fun i => decide (e=i)
    refine ⟨f,fun w => ?_,?_⟩
    · change G.boundary f w=false
      rw [G.boundary_single]; simp [endParity,cut,t,h]
    · change nsum G.edges (fun i => if f i then G.incidences v i else 0)=2
      simp only [f,decide_eq_true_eq,nsum_pick _ (List.nodup_finRange _) e,List.mem_finRange,↓reduceIte]
      simp [incidences,t,h]
  · obtain ⟨e,_,atv⟩ := incident_exists (fun _ => true) v pos
    let allowed := fun a => !(G.incident v a)
    let rep := G.representative allowed
    let w := G.otherEnd v e
    have different {i : G.Edge} (hit : G.incident v i=true) : G.otherEnd v i≠v := by
      simp only [incident,Bool.or_eq_true,decide_eq_true_eq] at hit
      unfold otherEnd; split
      next h => exact fun hh => loop ⟨_,h,hh⟩
      next h => exact h
    have repDiff : rep v≠rep w := by
      let S := fun u => decide (u=v)
      have closed (i : G.Edge) (hi : allowed i=true) : G.cut S i=false := by
        simp [allowed,incident] at hi
        simp [cut,S,hi]
      have hv := G.representative_closed allowed v S closed
      have hw := G.representative_closed allowed w S closed
      change S (rep v)=S v at hv; change S (rep w)=S w at hw
      intro id
      rw [id,hw] at hv; simp [S,w,different atv] at hv
    let S := fun u => decide (rep u=rep w)
    have crosse : G.cut S e=true := by rw [cut_at_incident S atv]; simp [S,w,repDiff]
    obtain ⟨a,ne,crossa⟩ := another_on_cut br S e crosse
    have atva : G.incident v a=true := by
      cases h : G.incident v a with
      | true => rfl
      | false =>
        have repEq := G.representative_edge allowed a (by simp [allowed,h])
        change rep (G.tail a)=rep (G.head a) at repEq
        simp [cut,S,repEq] at crossa
    have matchingEnd : rep (G.otherEnd v a)=rep w := by
      rw [cut_at_incident S atva] at crossa
      simpa [S,repDiff] using crossa
    let pair := fun i => decide (i=e ∨ i=a)
    have balanced (U : G.Vertex → Bool) (closed : ∀ i, allowed i=true → G.cut U i=false) : G.crossing pair U%2=0 := by
      have eq : U (G.otherEnd v a)=U w := by
        have h1 := G.representative_closed allowed (G.otherEnd v a) U closed
        have h2 := G.representative_closed allowed w U closed
        exact h1.symm.trans ((congrArg U matchingEnd).trans h2)
      have equal : G.cut U a=G.cut U e := by rw [cut_at_incident U atva,cut_at_incident U atv,eq]
      have term (i : G.Edge) : (pair i && G.cut U i).toNat = if i=e ∨ i=a then (G.cut U i).toNat else 0 := by
        by_cases h : i=e ∨ i=a <;> simp only [pair,h,decide_true,decide_false,Bool.true_and,Bool.false_and,↓reduceIte,Bool.toNat_false]
      unfold crossing size; rw [← nsum_bool]
      simp only [term,two_points (Ne.symm ne),equal]; omega
    obtain ⟨f,even,agree⟩ := G.binary_lift allowed pair balanced
    refine ⟨f,even,?_⟩
    have contribute (i : G.Edge) : (if f i then G.incidences v i else 0) =
        if i=e ∨ i=a then G.incidences v i else 0 := by
      cases hit : G.incident v i with
      | true => simp [agree i (by simp [allowed,hit]),pair]
      | false => simp [incident] at hit; simp [incidences,hit]
    have one (i : G.Edge) (hit : G.incident v i=true) : G.incidences v i = 1 := by
      simp [incident] at hit
      have bad := fun h k => loop ⟨i,h,k⟩
      by_cases t : G.tail i=v <;> by_cases h : G.head i=v <;> simp_all [incidences]
    change nsum G.edges (fun i => if f i then G.incidences v i else 0)=2
    simp only [contribute,two_points (Ne.symm ne),one e atv,one a atva]

/-- Choose one half-edge with value one and one with value zero. -/
theorem split_choice (G : Graph) (br : G.Bridgeless) (v : G.Vertex) (high : 4 ≤ G.degree (fun _ => true) v) :
    ∃ s : G.Split, s.vertex=v ∧ s.moved (fun _ => true)=2 ∧ s.graph.Bridgeless := by
  obtain ⟨f,even,deg⟩ := degree_two_witness G br v (by omega)
  have hc := complement_degree f v
  obtain ⟨e,ef,ev⟩ := incident_exists f v (by omega)
  obtain ⟨a,af,av⟩ := incident_exists (complement f) v (by omega)
  have off : f a=false := by simpa [complement] using af
  have ne : e≠a := by intro h; rw [h,off] at ef; contradiction
  let chosen := fun i => decide (i=e ∨ i=a)
  let t := fun i => chosen i && decide (G.tail i=v)
  let h := fun i => chosen i && !(decide (G.tail i=v))
  let s : G.Split := {
    vertex := v, moveTail := t, moveHead := h
    tailAt := fun i ht => of_decide_eq_true (((Bool.and_eq_true _ _).mp ht).2)
    headAt := by
      intro i hi
      have parts := (Bool.and_eq_true _ _).mp hi
      have pick : i=e ∨ i=a := of_decide_eq_true parts.1
      have hit : G.incident v i=true := by rcases pick with rfl|rfl <;> assumption
      simp [incident] at hit
      have nt : G.tail i≠v := by simpa using parts.2
      exact hit.resolve_left nt }
  have calcMoved (g : G.Mask) : s.moved g=(g e).toNat+(g a).toNat := by
    have term (i : G.Edge) : (if g i then (t i).toNat+(h i).toNat else 0) =
        if i=e ∨ i=a then (g i).toNat else 0 := by
      by_cases pick : i=e ∨ i=a <;> cases b : g i <;> by_cases tail : G.tail i=v <;> simp [t,h,chosen,pick,tail] <;> grind
    unfold Split.moved; change nsum G.edges (fun i => if g i then (t i).toNat+(h i).toNat else 0)=_
    simp only [term,two_points ne]
  refine ⟨s,rfl,?_,s.bridgeless br f even ?_⟩
  · rw [calcMoved]; rfl
  · rw [calcMoved,ef,off]; decide

end ShortestCycleCover.Graph
