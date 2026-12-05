import ShortestCycleCover.GeneralEars
import ShortestCycleCover.ProjectedA

namespace ShortestCycleCover.Graph

theorem degrees_subtract (G : Graph) {p C : G.Mask} (sub : Submask p C) (v : G.Vertex) :
    G.degree p v+G.degree (surviving C p) v=G.degree C v := by
  unfold degree
  change nsum G.edges _+nsum G.edges _=nsum G.edges _
  rw [← nsum_add]; apply nsum_congr; intro e _
  have := sub e
  cases a : p e <;> cases b : C e <;> simp_all [surviving]

theorem circuit_minimal {G : Graph} {C p : G.Mask} (circ : G.Circuit C) (sub : Submask p C)
    (even : G.Even p) (pos : 0<G.size p) : p=C := by
  let S := G.verticesOf p
  have filled (v : G.Vertex) (hv : S v=true) : G.degree (surviving C p) v=0 := by
    have d := G.degrees_subtract sub v
    have bound := circ.2.1 v; have even' := (even_iff_degree ..).mp even v
    have hp : 0<G.degree p v := of_decide_eq_true hv
    omega
  have saturated (v : G.Vertex) (hv : S v=true) (e : G.Edge) (he : C e=true)
      (hit : G.tail e=v ∨ G.head e=v) : p e=true := by
    cases off : p e with
    | true => rfl
    | false =>
      have non : surviving C p e=true := by simp [surviving,he,off]
      have h := G.degree_hits_end non; have zero := filled _ hv
      rcases hit with ht|hh <;> simp_all
  have closed (e : G.Edge) (he : C e=true) : G.cut S e=false := by
    cases a : S (G.tail e) <;> cases b : S (G.head e)
    · simp [cut,a,b]
    · have hp := saturated _ b e he (Or.inr rfl)
      have := (G.internal_edges p e hp).1; change S _=true at this; simp_all
    · have hp := saturated _ a e he (Or.inl rfl)
      have := (G.internal_edges p e hp).2; change S _=true at this; simp_all
    · simp [cut,a,b]
  obtain ⟨e,he⟩ := (G.size_positive_iff p).mp pos
  have two (i : G.Edge) (inside : C i=true) : G.degree C (G.tail i)=2 := by
    have h := (G.degree_hits_end inside).1
    have := circ.2.1 (G.tail i); omega
  rcases circ.2.2 S closed with yes|no
  · funext i; cases ci : C i with
    | true => exact saturated _ (yes _ (two i ci)) i ci (Or.inl rfl)
    | false => have := sub i; cases pi : p i <;> simp_all
  · have off := no _ (two e (sub e he))
    have on := (G.internal_edges p e he).1; change S _=true at on; simp_all

theorem circuit_after_contraction (G : Graph) (C R : G.Mask) (circ : G.Circuit C)
    (sub : Submask R C) (left : 0<G.size (surviving C R)) :
    (G.collapse R).Circuit (surviving C R) := by
  obtain ⟨P,part,pcirc⟩ := circuit_in_even (surviving_even R C (circuit_even circ)) left
  obtain ⟨g,eg,agree⟩ := G.lift_even R P (circuit_even pcirc)
  have incl : Submask g C := by
    intro e he; cases h : R e with
    | true => exact sub e h
    | false => rw [agree _ h] at he; exact ((Bool.and_eq_true _ _).mp (part _ he)).1
  obtain ⟨i,hi⟩ := (G.size_positive_iff P).mp pcirc.1
  have outside (e : G.Edge) (he : P e=true) : R e=false := by
    have h := ((Bool.and_eq_true _ _).mp (part e he)).2; simpa using h
  have ge := (agree i (outside _ hi)).trans hi
  have eq := circuit_minimal circ incl eg ((G.size_positive_iff g).mpr ⟨i,ge⟩)
  have back : P=surviving C R := by
    funext e; cases h : R e with
    | true => have := fun hP => outside e hP; cases pe : P e <;> simp_all [surviving]
    | false => have a := agree _ h; rw [eq] at a; simp [surviving,h,a]
  exact back ▸ pcirc

theorem repairable_of_internal {G : Graph} (D : G.Mask) (forest : G.Forest D) (p : ZeroBudget G)
    (pent : G.Pentagon p.mask) (ceiling : 1 ≤ p.ceiling) (marked : ∃ e, p.mask e=true ∧ D e=true) :
    G.Repairable D p := by
  let R := fun e => p.mask e && D e
  have sub : Submask R p.mask := fun e h => ((Bool.and_eq_true _ _).mp h).1
  have positive : 0<G.size (surviving p.mask R) := by
    by_cases non : ∃ e, p.mask e=true ∧ D e=false
    · obtain ⟨e,he,hd⟩ := non; apply (G.size_positive_iff _).mpr; exact ⟨e,by simp [surviving,R,he,hd]⟩
    · have all (e : G.Edge) (he : p.mask e=true) : D e=true := by
        cases h : D e with
        | true => rfl
        | false => exact False.elim (non ⟨e,he,h⟩)
      obtain ⟨e,he,_⟩ := marked
      have off := forest _ all (circuit_even pent.1) e; simp_all
  refine ⟨ceiling,circuit_after_contraction G p.mask R pent.1 sub positive,?_⟩
  have strict : G.size (surviving p.mask R) < G.size p.mask := by
    unfold size; simp only [← nsum_bool]; apply count_strict
    · intro e _; unfold surviving; cases p.mask e <;> cases R e <;> decide
    · obtain ⟨e,he,hd⟩ := marked
      exact ⟨e,List.mem_finRange _,by simp [surviving,R,he,hd]⟩
  change G.size (surviving p.mask R) ≤ 4; have := pent.2; omega

end ShortestCycleCover.Graph
