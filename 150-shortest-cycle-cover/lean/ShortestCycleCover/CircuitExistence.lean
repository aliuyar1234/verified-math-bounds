import ShortestCycleCover.ProjectedFactors

namespace ShortestCycleCover.Graph

@[reducible] def trim (G : Graph) (P : G.Mask) : Graph where
  n := G.n+1
  m := G.m
  tail e := if P e then (G.tail e).castSucc else Fin.last G.n
  head e := if P e then (G.head e).castSucc else Fin.last G.n

theorem trim_degree (G : Graph) (P f : G.Mask) (v : G.Vertex) :
    (G.trim P).degree f v.castSucc=G.degree (fun e => P e && f e) v := by
  have ne : Fin.last G.n≠v.castSucc := by intro h; have := congrArg Fin.val h; change G.n=v.val at this; omega
  have ll (x : G.Vertex) : x.castSucc=v.castSucc ↔ x=v := ⟨fun h => Fin.ext (congrArg (fun z : Fin (G.n+1) => z.val) h),fun h => h ▸ rfl⟩
  unfold degree
  apply nsum_congr; intro e _
  cases p : P e <;> cases a : f e <;> simp [trim,p,a,ne,ll]

theorem trim_brdg {G : Graph} (P : G.Mask) (ef : G.Even P) : (G.trim P).Bridgeless := by
  intro S one
  have parity := G.even_balanced P ef (fun v => S v.castSucc)
  have eq : (G.trim P).size ((G.trim P).cut S)=G.crossing P (fun v => S v.castSucc) := by
    apply congrArg List.length
    apply List.filter_congr; intro e _
    cases h : P e <;> simp [cut,h]
  rw [← eq,one] at parity; contradiction

theorem size_mono {G : Graph} {p q : G.Mask} (sub : Submask p q) : G.size p ≤ G.size q := by
  unfold size; simp only [← nsum_bool]
  apply nsum_mono; intro e _
  have := sub e; cases a : p e <;> cases b : q e <;> simp_all

theorem size_positive_iff (G : Graph) (f : G.Mask) : 0<G.size f ↔ ∃ e, f e=true := by
  constructor
  · intro h
    by_cases some : ∃ e, f e=true
    · exact some
    · have z : G.size f=0 := by unfold size; rw [List.filter_eq_nil_iff.mpr (fun x _ hx => some ⟨x,hx⟩)]; rfl
      omega
  · intro ⟨e,he⟩; exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _,he⟩)

theorem minimal_even {G : Graph} {F : G.Mask} (ef : G.Even F) (nonempty : 0<G.size F) :
    ∃ P : G.Mask, Submask P F ∧ G.Even P ∧ 0<G.size P ∧
      ∀ p : G.Mask, Submask p P → G.Even p → 0<G.size p → p=P := by
  obtain ⟨_,⟨P,sub,ep,non,rfl⟩,minimal⟩ := min_exists (fun k => ∃ p : G.Mask,
    Submask p F ∧ G.Even p ∧ 0<G.size p ∧ G.size p=k) ⟨F,fun _ h => h,ef,nonempty,rfl⟩
  refine ⟨P,sub,ep,non,?_⟩
  intro p inP even pos
  have size := minimal _ ⟨p,fun e h => sub e (inP e h),even,pos,rfl⟩
  funext e
  have he := inP e
  cases a : p e <;> cases b : P e <;> try rfl
  · have contra : G.size p<G.size P := by
      unfold Graph.size; simp only [← nsum_bool]
      apply count_strict
      · intro i _; have := inP i; cases hx : p i <;> cases hy : P i <;> simp_all
      · exact ⟨e,List.mem_finRange _,by simp [a,b]⟩
    omega
  · simp_all

theorem circuit_in_even {G : Graph} {F : G.Mask} (ef : G.Even F) (nonempty : 0<G.size F) :
    ∃ P : G.Mask, Submask P F ∧ G.Circuit P := by
  obtain ⟨P,sub,ep,non,minimal⟩ := minimal_even ef nonempty
  have degrees (v : G.Vertex) : G.degree P v=0 ∨ G.degree P v=2 := by
    by_cases zero : G.degree P v=0
    · exact Or.inl zero
    · have pos : 0<(G.trim P).wholeDegree v.castSucc := by
        have h := G.trim_degree P (fun _ => true) v
        simpa [wholeDegree,Bool.and_true] using (show 0<(G.trim P).degree (fun _ => true) v.castSucc by rw [h]; simpa using Nat.pos_of_ne_zero zero)
      obtain ⟨g,even,two⟩ := degree_two_witness _ (trim_brdg _ ep) v.castSucc pos
      let f : G.Mask := fun e => P e && g e
      have deg (w : G.Vertex) : (G.trim P).degree g w.castSucc=G.degree f w := G.trim_degree P g w
      rw [deg] at two
      have e : G.Even f := (even_iff_degree ..).mpr (fun w => by rw [← deg]; exact (even_iff_degree ..).mp even _)
      obtain ⟨i,hi,_⟩ := incident_exists f v (by omega)
      have eq := minimal f (fun e h => ((Bool.and_eq_true _ _).mp h).1) e ((G.size_positive_iff _).mpr ⟨i,hi⟩)
      exact Or.inr (eq ▸ two)
  refine ⟨P,sub,non,degrees,?_⟩
  intro S closed
  by_cases some : ∃ v, G.degree P v=2 ∧ S v=true
  · obtain ⟨v,hv,sv⟩ := some
    let f := fun e => P e && S (G.tail e)
    have degree (w : G.Vertex) : G.degree f w=if S w then G.degree P w else 0 := by
      have count (e : G.Edge) : (if f e then G.incidences w e else 0)=
          if S w then (if P e then G.incidences w e else 0) else 0 := by
        cases he : P e with
        | false => simp [f,he]
        | true =>
          have eq : S (G.tail e)=S (G.head e) := by
            have := closed e he; unfold cut at this
            cases a : S (G.tail e) <;> cases b : S (G.head e) <;> simp_all
          by_cases t : G.tail e=w <;> by_cases h : G.head e=w <;> cases state : S w <;> simp_all [f,incidences]
      change nsum G.edges (fun e => if f e then G.incidences w e else 0)=_
      simp only [count]; cases S w with
      | false => simp only [Bool.false_eq_true,↓reduceIte,nsum_const,Nat.zero_mul]
      | true => rfl
    have even : G.Even f := (even_iff_degree ..).mpr (fun w => by rw [degree]; cases S w <;> simp [((even_iff_degree ..).mp ep w)])
    have nonf : 0<G.degree f v := by rw [degree,sv,hv]; decide
    obtain ⟨e,he,_⟩ := incident_exists f v nonf
    have equality := minimal _ (fun i hi => ((Bool.and_eq_true _ _).mp hi).1) even ((G.size_positive_iff _).mpr ⟨e,he⟩)
    left; intro w hw
    change f=P at equality
    have d := degree w; rw [equality,hw] at d
    cases side : S w with
    | true => rfl
    | false => rw [side] at d; contradiction
  · right; intro w hw; cases side : S w with
                       | false => rfl
                       | true => exact False.elim (some ⟨w,hw,side⟩)

end ShortestCycleCover.Graph
