import AcyclicIndex.Available
import AcyclicIndex.Erasure

namespace AcyclicIndex.Codegree
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

def links (u : V) : List V → List (Sym2 V)
  | [] => []
  | x::xs => s(u,x)::links x xs

omit [Fintype V]  [DecidableEq V] in
@[simp] theorem links_length (u : V) (xs : List V) : (links u xs).length = xs.length := by
  induction xs generalizing u <;> simp [links, *]

omit [Fintype V]  [DecidableEq V] in
private theorem walk_links {H : SimpleGraph V} {u v : V} (p : H.Walk u v) :
    links u p.support.tail = p.edges := by
  induction p with
  | nil => rfl
  | @cons u x v h p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.edges_cons]
    conv_lhs => rw [← p.cons_tail_support]
    simpa [links] using congrArg (s(u,x) :: ·) ih

omit [Fintype V]  [DecidableEq V]  [DecidableEq C] in
theorem alternating_of_chain {f : Painting V C} (hp : Proper f) (xs : List V) (u : V) (a c : C)
    (chain : (u::xs).IsChain (fun v w => f s(v,w) = some a ∨ f s(v,w) = some c))
    (distinct : (u::xs).Nodup) (start : ∀ x ∈ xs, f s(u,x) ≠ some c) :
    Alternates f a c (links u xs) := by
  induction xs generalizing u a c with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hu, hrest⟩ := List.isChain_cons_cons.mp chain
    have hfirst := hu.resolve_right (start x (by simp))
    refine ⟨hfirst, ih x c a (hrest.imp (fun _ _ h => h.symm)) (List.nodup_cons.mp distinct).2 ?_⟩
    intro w hw he
    have hx : f s(x,u) = some a := by rwa [show s(x,u) = s(u,x) from Sym2.eq_swap]
    have eq := hp x u w a hx he
    exact (List.nodup_cons.mp distinct).1 (eq ▸ List.mem_cons_of_mem _ hw)

omit [Fintype V]  [DecidableEq V] in
private theorem last_link (u v : V) (xs : List V) :
    ∃ x, (links u (xs++[v])).getLast? = some s(x,v) := by
  induction xs generalizing u with
  | nil => exact ⟨u,rfl⟩
  | cons x xs ih =>
    obtain ⟨z,hz⟩ := ih x
    refine ⟨z,?_⟩
    cases xs <;> simpa [links] using hz

omit [Fintype V]  [DecidableEq V]  [DecidableEq C] in
private theorem odd_alternation {f : Painting V C} {a c : C} (es : List (Sym2 V))
    (alt : Alternates f a c es) (hn : es ≠ [])
    (last : ∀ e, es.getLast? = some e → f e ≠ some c) :
    ∃ j : Nat, es.length = 2*j+1 := by
  match es with
  | [] => exact (hn rfl).elim
  | [_] => exact ⟨0,rfl⟩
  | [e,g] => exact (last g rfl alt.2.1).elim
  | e::g::z::zs =>
    have hlast (x) (hx : (z::zs).getLast? = some x) : f x ≠ some c := last x (by simpa using hx)
    obtain ⟨j,hj⟩ := odd_alternation (z::zs) alt.2.2 (by simp) hlast
    exact ⟨j+1,by simp only [List.length_cons] at *; omega⟩

theorem completion_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (prev here goal : V) (xs : List V) (n : Nat) (len : xs.length = n+1)
    (chain : (here::(xs++[goal])).IsChain G.Adj) (distinct : (here::(xs++[goal])).Nodup)
    (hn : xs.head? ≠ some prev) :
    xs ∈ completions G prev here goal n := by
  induction n generalizing prev here xs with
  | zero =>
    match xs with
    | [x] =>
      have h := List.isChain_cons_cons.mp chain
      have hh := (List.isChain_cons_cons.mp h.2).1
      have hne : here ≠ goal := by simpa using (List.nodup_cons.mp distinct).1 ∘ (fun e => List.mem_cons_of_mem x (List.mem_singleton.mpr e))
      simp only [completions, ite_eq_right hne, mem_image]
      refine ⟨x,mem_inter.mpr ⟨mem_erase.mpr ⟨by simpa using hn,by simpa using h.1⟩,by simpa using hh.symm⟩,rfl⟩
    | [] => simp at len
    | _::_::_ => simp at len
  | succ n ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨hfirst,htail⟩ := List.isChain_cons_cons.mp chain
      have hd := List.nodup_cons.mp distinct
      apply mem_biUnion.mpr
      refine ⟨x,mem_erase.mpr ⟨by simpa using hn,by simpa using hfirst⟩,mem_image.mpr ⟨xs,?_,rfl⟩⟩
      apply ih here x xs (by simpa using len) htail hd.2
      cases xs with
      | nil => simp
      | cons y ys =>
        simp only [List.head?_cons, ne_eq, Option.some.injEq]
        intro he
        subst y
        exact hd.1 (by simp)


omit [Fintype V] in
private theorem bad_reaches {f : Painting V C} (ha : Acyclic f) {u v : V} {c : C}
    (bad : ¬Acyclic (Function.update f s(u,v) (some c))) :
    ∃ a : C, (pairGraph f a c).Reachable u v := by
  classical
  by_contra! h
  apply bad
  intro a b
  let g := Function.update f s(u,v) (some c)
  have supBound (i j : C) : pairGraph g i j ≤ pairGraph f i j ⊔ SimpleGraph.edge u v := by
    intro x y he
    by_cases hxy : s(x,y) = s(u,v)
    · exact Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Sym2.eq_iff.mp hxy,he.1⟩)
    · exact Or.inl ⟨he.1, by simpa [g,Function.update_of_ne hxy] using he.2⟩
  have swap (i j) : pairGraph f i j = pairGraph f j i := by
    ext x y
    change (_ ∧ (_ ∨ _)) ↔ (_ ∧ (_ ∨ _))
    rw [or_comm]
  by_cases hb : b = c
  · subst b
    exact ((ha a c).sup_edge_of_not_reachable (h a)).anti (supBound a c)
  by_cases haa : a = c
  · subst a
    have hn : ¬(pairGraph f c b).Reachable u v := by rw [swap c b]; exact h b
    exact ((ha c b).sup_edge_of_not_reachable hn).anti (supBound c b)
  apply (ha a b).anti
  intro x y ⟨hne,hcol⟩
  refine ⟨hne,?_⟩
  by_cases hxy : s(x,y) = s(u,v)
  · simp [hxy, Ne.symm haa, Ne.symm hb] at hcol
  · simpa [Function.update_of_ne hxy] using hcol

omit [Fintype V]  [DecidableEq V]  [DecidableEq C] in
private theorem colors_on {f : Painting V C} {a b : C} {es : List (Sym2 V)}
    (alt : Alternates f a b es) : ∀ e ∈ es, ∃ t, f e = some t := by
  induction es generalizing a b with
  | nil => simp
  | cons g es ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_,alt.1⟩
    · exact ih alt.2 e he

/-- A failed locally legal extension has an anchored, odd-length alternating path.
Its interior vertices are a member of the structurally bounded search family. -/
theorem long_obstruction (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : Sym2 V → Finset C} {S : Finset (Sym2 V)} {u v : V} {f : Painting V C} {c : C}
    (adj : G.Adj u v) (sub : S ⊆ G.edgeFinset) (missing : s(u,v) ∉ S)
    (hf : f ∈ colorings L S) (hc : c ∈ L s(u,v)) (legal : c ∉ blocked G f u v)
    (bad : ¬Acyclic (Function.update f s(u,v) (some c))) :
    ∃ j ∈ range (Fintype.card V), ∃ xs ∈ completions G v u v (2*j+3),
      xs.length = 2*j+4 ∧ (f,c) ∈ fiber L S s(u,v) (links u (xs++[v])) := by
  classical
  obtain ⟨_,hs,hp,ha⟩ := mem_colorings.mp hf
  have missing' : s(v,u) ∉ S := by rwa [show s(v,u) = s(u,v) from Sym2.eq_swap]
  have front (x) : f s(u,x) ≠ some c := fun hx =>
    legal (mem_union_left _ (mem_union_left _ (observed_star G hs sub missing hx)))
  have back (x) : f s(v,x) ≠ some c := fun hx =>
    legal (mem_union_left _ (mem_union_right _ (observed_star G hs sub missing' hx)))
  obtain ⟨a,reach⟩ := bad_reaches ha bad
  obtain ⟨p,hpPath⟩ := reach.exists_isPath
  obtain ⟨xs,hvs⟩ : ∃ xs : List V, p.support = u::(xs++[v]) := by
    cases p with
    | nil => exact (adj.ne rfl).elim
    | cons h q =>
      refine ⟨q.support.dropLast,?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.cons.injEq, true_and]
      conv_rhs => rhs; rw [← q.getLast_support]
      exact (List.dropLast_concat_getLast q.support_ne_nil).symm
  have nd : (u::(xs++[v])).Nodup := hvs ▸ hpPath.support_nodup
  have chain : (u::(xs++[v])).IsChain (pairGraph f a c).Adj := hvs ▸ p.isChain_adj_support
  have alt := alternating_of_chain hp (xs++[v]) u a c (chain.imp (fun _ _ h => h.2)) nd (fun x _ => front x)
  let es := links u (xs++[v])
  have heq : es = p.edges := by simpa [es,hvs] using walk_links p
  have elen : es.length = xs.length+1 := by simp [es]
  have endEdge := last_link u v xs
  obtain ⟨j,hj⟩ := odd_alternation es alt (by intro h; simp [h] at elen) (by
    obtain ⟨x,hx⟩ := endEdge
    intro e h
    have he : s(x,v) = e := Option.some.inj (hx.symm.trans h)
    subst e
    rw [show s(x,v) = s(v,x) from Sym2.eq_swap]
    exact back x)
  have hxs : xs.length = 2*j := by omega
  match j with
  | 0 =>
    have hv : xs = [] := List.length_eq_zero_iff.mp (by simpa using hxs)
    subst xs
    exact (missing ((hs _).mp ⟨_,alt.1⟩)).elim
  | 1 =>
    have shape : ∃ x y, xs = [x,y] := by
      match xs with
      | [x,y] => exact ⟨x,y,rfl⟩
      | [] | [_] | _::_::_::_ => simp at hxs
    obtain ⟨x,y,rfl⟩ := shape
    exact (legal (square_blocked G hs sub hp missing alt.1
      (by rw [show s(v,y) = s(y,v) from Sym2.eq_swap]; exact alt.2.2.1) alt.2.1)).elim
  | k+2 =>
    have hlen : xs.length = 2*k+4 := by omega
    have bound := nd.length_le_card
    simp only [List.length_cons,List.length_append] at bound
    refine ⟨k,mem_range.mpr (by omega),xs,?_,hlen,?_⟩
    · refine completion_mem G v u v xs _ (by omega) ?_ nd ?_
      · apply chain.imp
        intro x y h
        have hx := (hs s(x,y)).mp (h.2.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩))
        simpa using sub hx
      · cases xs with
        | nil => simp
        | cons z zs =>
          simp only [List.head?_cons, ne_eq, Option.some.injEq]
          rintro rfl
          simpa using (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    · apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨hf,hc⟩,by change es.Nodup; rw [heq]; exact hpPath.isTrail.edges_nodup,?_,a,alt⟩
      intro e he
      exact (hs _).mp (colors_on alt _ (List.mem_toFinset.mp he))

end AcyclicIndex.Codegree
