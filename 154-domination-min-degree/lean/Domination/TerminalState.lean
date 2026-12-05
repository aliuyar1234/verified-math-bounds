import Domination.Pieces

namespace Domination

/-- Hypotheses inside the contradiction step for a fixed residual state. -/
structure Terminal (r : Row) (G : SimpleGraph n) (D : List (Fin n)) : Prop where
  minimal : ∀ x, r.params.d ≤ degree G x
  distinct : D.Nodup
  stuck : ∀ A, ¬ GoodMove r.params G D A

def dominatedVertices (G : SimpleGraph n) (D : List (Fin n)) := (List.finRange n).filter (covers G D)
def blueNeighbors (G : SimpleGraph n) (D : List (Fin n)) (x : Fin n) :=
  (dominatedVertices G D).filter (G.adj x)

theorem mem_blueNeighbors (G : SimpleGraph n) (D : List (Fin n)) (x b : Fin n) :
    b ∈ blueNeighbors G D x ↔ covers G D b = true ∧ G.adj x b = true := by
  simp [blueNeighbors,dominatedVertices, and_comm]

theorem blueNeighbors_nodup (G : SimpleGraph n) (D : List (Fin n)) (x : Fin n) :
    (blueNeighbors G D x).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_finRange n))

namespace Terminal
variable {r : Row} {G : SimpleGraph n} {D : List (Fin n)}

theorem white_cap (s : Terminal r G D) (x) (hx : x ∈ white G D) : whiteDegree G (white G D) x ≤ 2 :=
  (degree_reduction r G D s.distinct s.minimal s.stuck).1 x hx

theorem blue_cap (s : Terminal r G D) (b) (hb : covers G D b = true) : whiteDegree G (white G D) b ≤ 3 :=
  (degree_reduction r G D s.distinct s.minimal s.stuck).2 b hb

theorem blue_count (s : Terminal r G D) (x) :
    r.params.d-whiteDegree G (white G D) x ≤ (blueNeighbors G D x).length := by
  have hh := blue_degree_at_white G D x
  have hm := s.minimal x
  unfold blueNeighbors dominatedVertices
  omega

theorem isolate_cap (s : Terminal r G D) {b x : Fin n} (hb : covers G D b = true)
    (hx : x ∈ white G D) (k0 : whiteDegree G (white G D) x=0) (adj : G.adj b x = true) :
    whiteDegree G (white G D) b ≤ 2 := by
  have bound := s.blue_cap b hb
  by_cases large : whiteDegree G (white G D) b=3
  · exact False.elim (s.stuck [b] (blue_three_at_isolate_good r G D s.distinct s.minimal
      s.white_cap s.blue_cap b x hb large (List.mem_filter.mpr ⟨hx,adj⟩) k0))
  · omega

theorem unique_isolate (s : Terminal r G D) {b x y : Fin n} (hb : covers G D b = true)
    (hx : x ∈ white G D) (hy : y ∈ white G D) (kx : whiteDegree G (white G D) x=0)
    (ky : whiteDegree G (white G D) y=0) (ax : G.adj b x = true) (ay : G.adj b y = true) : x=y := by
  by_cases he : x=y
  · exact he
  have hm := s.isolate_cap hb hx kx ax
  let L := (white G D).filter (G.adj b)
  have xL : x ∈ L := List.mem_filter.mpr ⟨hx,ax⟩
  have yL : y ∈ L := List.mem_filter.mpr ⟨hy,ay⟩
  have lo := (show [x,y].Nodup by simp [he]).length_le_of_subset (show [x,y] ⊆ L by simpa using And.intro xL yL)
  have hh : whiteDegree G (white G D) b=2 := by change L.length≤2 at hm; change L.length=2; simp at lo; omega
  exact False.elim (s.stuck [b] (blue_two_isolates_good r G D s.distinct s.minimal
    (fun z hz a ha h0 => s.isolate_cap hz (List.mem_filter.mp ha).1 h0 (List.mem_filter.mp ha).2) b hb hh (by
      intro a ha
      obtain eq | eq := two_only L hm xL yL he ha
      · exact eq ▸ kx
      · exact eq ▸ ky)))

theorem cycle_four_or_seven (s : Terminal .four G D) (C : Cycle n) (hc : (Piece.cycle C).Valid G D) :
    C.len=4 ∨ C.len=7 := by
  by_cases h4 : C.len=4
  · exact Or.inl h4
  by_cases h7 : C.len=7
  · exact Or.inr h7
  have use := cycle_cost_ratio C.len C.large h4 h7
  obtain ⟨hcost,hsub,cover⟩ := C.cover_spec G hc.2.1
  have bound (x) (hx : x ∈ C.nodes) : whiteDegree G (white G D) x ≤ 2 := Nat.le_of_eq (hc.2.2 x hx)
  have rate : Row.four.params.stageRate 2 = 8 := by decide
  have price : Row.four.params.T*C.cover.length ≤ C.nodes.length*
      (Row.four.params.w+(Row.four.params.d-2)*Row.four.params.stageRate 2) := by
    rw [rate,hcost,C.length_nodes]
    change 369*((C.len+2)/3) ≤ C.len*149
    omega
  exact False.elim (s.stuck _ (good_covered_block .four G D C.nodes C.cover s.distinct s.minimal 2
    (fun _ => s.blue_cap) (Piece.cycle C).nodes_nonempty C.nodup ((Piece.cycle C).closed hc) hsub bound cover price))

end Terminal
end Domination
