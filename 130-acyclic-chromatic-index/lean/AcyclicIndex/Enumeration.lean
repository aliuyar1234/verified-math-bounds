import AcyclicIndex.FiniteGraph

namespace AcyclicIndex.Graph

private theorem search_complete (g : Graph) (root second here : Nat)
    (past future : List Nat) (fuel : Nat)
    (walk : (here::(future++[root])).IsChain (fun x y => y ∈ g.neighbors x))
    (fresh : (past.reverse ++ future).Nodup)
    (lo : ∀ x ∈ future, root < x)
    (orient : second < (here::future).getLast (by simp))
    (time : future.length < fuel) :
    past.reverse ++ future ∈ g.search root second here past fuel := by
  induction future generalizing here past fuel with
  | nil =>
    cases fuel with
    | zero => simp at time
    | succ k =>
      apply List.mem_flatMap.mpr
      refine ⟨root,(List.isChain_cons_cons.mp walk).1,?_⟩
      have hs : second < here := orient
      simp [hs]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at time
    | succ k =>
      obtain ⟨hx,hwalk⟩ := List.isChain_cons_cons.mp walk
      have hlow := lo x (by simp)
      have hout : x ∉ past := by
        intro h
        exact (List.nodup_append.mp fresh).2.2 x (by simpa using h) x (by simp) rfl
      apply List.mem_flatMap.mpr
      refine ⟨x,hx,?_⟩
      have h := ih x (x::past) k hwalk (by simpa using fresh)
        (fun z hz => lo z (by simp [hz])) (by simpa using orient) (by simp at time; omega)
      simpa [hlow,ne_of_gt hlow,hout] using h

/-- A vertex list starts at its least vertex and takes the direction with
smaller second than last vertex. Every simple cycle has such a listing. -/
def CanonicalListing (g : Graph) (u v : Nat) (xs : List Nat) : Prop :=
  (u::v::xs).Nodup ∧ (∀ x ∈ u::v::xs, x < g.n) ∧
  (∀ x ∈ v::xs, u < x) ∧ v < (v::xs).getLast (by simp) ∧
  (u::v::(xs++[u])).IsChain (fun x y => y ∈ g.neighbors x)

theorem enumeration_complete (g : Graph) (u v : Nat) (xs : List Nat)
    (h : CanonicalListing g u v xs) : g.ids (u::v::xs) ∈ g.cycles := by
  obtain ⟨hd,hb,hl,hor,hwalk⟩ := h
  have hcard := List.toFinset_card_of_nodup hd
  have hsub : (u::v::xs).toFinset ⊆ Finset.range g.n := by
    intro x hx
    exact Finset.mem_range.mpr (hb _ (List.mem_toFinset.mp hx))
  have hlen := Finset.card_le_card hsub
  rw [hcard,Finset.card_range] at hlen
  obtain ⟨hf,hr⟩ := List.isChain_cons_cons.mp hwalk
  apply List.mem_flatMap.mpr
  refine ⟨u,List.mem_range.mpr (hb u (by simp)),List.mem_flatMap.mpr ⟨v,?_,?_⟩⟩
  · exact List.mem_filter.mpr ⟨hf,decide_eq_true (hl v (by simp))⟩
  · exact List.mem_map.mpr ⟨_,search_complete g u v v [v,u] xs g.n hr
      (by simpa using hd) (fun x hx => hl _ (by simp [hx])) hor (by simp at hlen; omega),rfl⟩


theorem valid_neighbors (g : Graph) (hv : g.valid = true) (x y : Fin g.n) :
    y.val ∈ g.neighbors x.val ↔ g.simpleGraph.Adj x y := by
  have well {a b : Nat} (h : (a,b) ∈ g.edges) : a < b := by
    have hh := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hv).1) _ h
    simpa using (Bool.and_eq_true_iff.mp hh).1
  change _ ↔ x ≠ y ∧ edge x.val y.val ∈ g.edges
  constructor
  · intro hm
    obtain ⟨⟨a,b⟩,hab,hf⟩ := List.mem_filterMap.mp hm
    have ha := well hab
    dsimp at hf
    split_ifs at hf with he he
    · have hax : a = x.val := by simpa using he
      have hby : b = y.val := Option.some.inj hf
      subst a; subst b
      exact ⟨fun h => (by omega : x.val ≠ y.val) (congrArg Fin.val h),by simpa [edge,Nat.min_eq_left ha.le,Nat.max_eq_right ha.le] using hab⟩
    · have hbx : b = x.val := by simpa using he
      have hay : a = y.val := Option.some.inj hf
      subst a; subst b
      exact ⟨fun h => (by omega : x.val ≠ y.val) (congrArg Fin.val h),by simpa [edge,Nat.min_eq_right ha.le,Nat.max_eq_left ha.le] using hab⟩
  · rintro ⟨hne,he⟩
    apply List.mem_filterMap.mpr
    refine ⟨_,he,?_⟩
    have hn : x.val ≠ y.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hn with h | h <;> simp [edge,h.le,h.ne]

end AcyclicIndex.Graph
