module

public import TotalColoring.Fan

/-!
# Vizing's theorem for finite simple graphs

Insert edges one by one. If no rotation already finishes the insertion,
map every reachable spoke to a spoke whose color is missing at its end.
The uncolored spoke is never in the image. Two reachable vertices therefore
lack the same color. Interchange this color and a color missing at the root
off the root component. Along an old fan, either a shorter prefix now works
or its next step is still available. One of the two vertices must now work.
-/

@[expose] public section
namespace TotalColoring.Vizing
open Finset Relation
open scoped Classical

variable {V K : Type*} [Fintype V] {E : V → V → Prop} {c : V → V → K} {u v : V}

/-- A fan with no immediate finish has a repeated missing color. -/
private theorem repeated (p : Proper E c) (symm : ∀ ⦃a b⦄, E a b → E b a)
    (gap : ¬E u v) (missing : ∀ a, ∃ i, Missing E c a i)
    (fail : ¬∃ d : V → V → K, Proper (withEdge E u v) d) :
    ∃ x y β, Fan E c u v x ∧ Fan E c u v y ∧ x ≠ y ∧
      Missing E c x β ∧ Missing E c y β := by
  let S := univ.filter (Fan E c u v)
  have mem (a) : a ∈ S ↔ Fan E c u v a := by simp [S]
  have next (a) : ∃ b, a ∈ S → E u b ∧ Missing E c a (c u b) := by
    by_cases ha : a ∈ S
    · obtain ⟨i, m⟩ := missing a
      have used : ∃ b, E u b ∧ c u b = i := by
        by_contra no
        have free : Missing E c u i := fun b e eq => no ⟨b, e, eq⟩
        exact fail (fill p symm ((mem a).mp ha) free m)
      obtain ⟨b, e, eq⟩ := used
      exact ⟨b, fun _ => ⟨e, eq.symm ▸ m⟩⟩
    · exact ⟨v, fun h => (ha h).elim⟩
  choose f hf using next
  have maps : Set.MapsTo f (↑S : Set V) (↑(S.erase v) : Set V) := by
    intro a ha
    obtain ⟨e, m⟩ := hf a ha
    have ne : f a ≠ v := fun eq => gap (eq ▸ e)
    exact mem_erase.mpr ⟨ne, (mem _).mpr (((mem a).mp ha).extend e m)⟩
  have hv : v ∈ S := (mem v).mpr ReflTransGen.refl
  obtain ⟨x, hx, y, hy, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (card_erase_lt_of_mem hv) maps
  refine ⟨x, y, c u (f x), (mem x).mp hx, (mem y).mp hy, ne, (hf x hx).2, ?_⟩
  rw [eq]
  exact (hf y hy).2

/-- Add just one edge to a loopless symmetric relation. -/
theorem insert_edge [DecidableEq K] (p : Proper E c)
    (symm : ∀ ⦃a b⦄, E a b → E b a) (loopless : ∀ ⦃a b⦄, E a b → a ≠ b)
    (gap : ¬E u v) (ne : u ≠ v) (missing : ∀ a, ∃ i, Missing E c a i) :
    ∃ d : V → V → K, Proper (withEdge E u v) d := by
  by_contra fail
  obtain ⟨α, mu⟩ := missing u
  obtain ⟨x, y, β, hx, hy, xy, mx, my⟩ := repeated p symm gap missing fail
  have diff {a} (h : Fan E c u v a) : a ≠ u := by
    rcases h.spoke with e | e
    · exact (loopless e).symm
    · exact fun eq => ne (eq.symm.trans e)
  obtain ⟨d, pd, root, endpt, change⟩ :=
    interchange symm p mu mx my (diff hx) (diff hy) xy
  have md : Missing E d u α := by
    intro b e
    rw [root]
    exact mu e
  have still {a} (r : Fan E c u v a) : Fan E d u v a := by
    unfold Fan at r
    induction r with
    | refl => exact ReflTransGen.refl
    | @tail a b _ e ih =>
      rcases change a (c u b) (mu e.1) e.2 with m | m
      · exact ih.extend e.1 (by rwa [root])
      · exact (fail (fill pd symm ih md m)).elim
  rcases endpt with m | m
  · exact fail (fill pd symm (still hx) md m)
  · exact fail (fill pd symm (still hy) md m)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At most one color per neighbor can be used or forbidden. -/
theorem unused {k : ℕ} (hk : G.maxDegree < k) (a : V) (f : V → Fin k) :
    ∃ i, ∀ b, G.Adj a b → f b ≠ i := by
  let used := (G.neighborFinset a).image f
  have lt : used.card < (univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (card_image_le.trans (G.degree_le_maxDegree a)) hk
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨i, fun b e eq => hi (mem_image.mpr ⟨b, (G.mem_neighborFinset a b).mpr e, eq⟩)⟩

/-- A symmetric matrix version, including the empty and edgeless graphs. -/
theorem matrix [DecidableEq V] :
    ∃ c : V → V → Fin (G.maxDegree + 1), Proper G.Adj c := by
  let K := Fin (G.maxDegree + 1)
  let rel := fun (S : Finset (Sym2 V)) (a b : V) => s(a, b) ∈ S
  have build (S : Finset (Sym2 V)) (sub : S ⊆ G.edgeFinset) :
      ∃ c : V → V → K, Proper (rel S) c := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ _ => ⟨0, Nat.succ_pos _⟩, fun _ _ => rfl, ?_⟩
      intro a b z e
      exact (notMem_empty _ e).elim
    | @insert e S gap ih =>
      have rep : ∃ u v, e = s(u, v) := Sym2.inductionOn e fun u v => ⟨u, v, rfl⟩
      obtain ⟨u, v, rfl⟩ := rep
      have small : S ⊆ G.edgeFinset := (subset_insert _ _).trans sub
      have adj {a b} (e : rel S a b) : G.Adj a b :=
        G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp (small e))
      have uv : G.Adj u v :=
        G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp (sub (mem_insert_self _ _)))
      have symm : ∀ ⦃a b⦄, rel S a b → rel S b a := by
        intro a b h
        unfold rel at *
        rwa [Sym2.eq_swap]
      obtain ⟨c, pc⟩ := ih small
      have missing (a) : ∃ i, Missing (rel S) c a i := by
        obtain ⟨i, hi⟩ := unused G (Nat.lt_succ_self _) a (c a)
        exact ⟨i, fun b e => hi b (adj e)⟩
      obtain ⟨d, pd⟩ := insert_edge pc symm (fun _ _ h => (adj h).ne)
        (u := u) (v := v) gap uv.ne missing
      have eq : rel (insert s(u, v) S) = withEdge (rel S) u v := by
        funext a b
        exact propext (mem_insert.trans or_comm)
      rw [eq]
      exact ⟨d, pd⟩
  have eq : rel G.edgeFinset = G.Adj := by
    funext a b
    exact propext (SimpleGraph.mem_edgeFinset.trans G.mem_edgeSet)
  simpa only [eq] using build G.edgeFinset (Finset.Subset.refl _)

/-- Greedy vertex coloring in any palette larger than the maximum degree. -/
theorem vertices {k : ℕ} (hk : G.maxDegree < k) :
    ∃ p : V → Fin k, ∀ ⦃x y⦄, G.Adj x y → p x ≠ p y := by
  have partialColor (S : Finset V) :
      ∃ p : V → Fin k, ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → p x ≠ p y := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hk⟩,
        fun _ _ h => (notMem_empty _ h).elim⟩
    | @insert a S _ ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨i, hi⟩ := unused G hk a p
      refine ⟨Function.update p a i, ?_⟩
      intro x y hx hy e
      by_cases xa : x = a
      · subst x
        rw [Function.update_self, Function.update_of_ne e.ne.symm]
        exact (hi y e).symm
      by_cases ya : y = a
      · subst y
        rw [Function.update_self, Function.update_of_ne xa]
        exact hi x e.symm
      rw [Function.update_of_ne xa, Function.update_of_ne ya]
      exact hp ((mem_insert.mp hx).resolve_left xa) ((mem_insert.mp hy).resolve_left ya) e
  obtain ⟨p, hp⟩ := partialColor univ
  exact ⟨p, fun _ _ => hp (mem_univ _) (mem_univ _)⟩

end TotalColoring.Vizing
