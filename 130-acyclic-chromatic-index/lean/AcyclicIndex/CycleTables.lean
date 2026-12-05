import AcyclicIndex.Graphs
import AcyclicIndex.Enumeration

namespace AcyclicIndex.Graph

/-- Preserve the vertex witnesses before converting them to edge IDs. -/
def vertexListings (g : Graph) : List (List Nat) :=
  (List.range g.n).flatMap fun u =>
    ((g.neighbors u).filter (u < ·)).flatMap fun v => g.search u v v [v,u] g.n

private theorem to_ids (g : Graph) : g.vertexListings.map g.ids = g.cycles := by
  simp [vertexListings, cycles, List.map_flatMap]

private instance (g : Graph) (u v : Nat) (xs : List Nat) : Decidable (g.CanonicalListing u v xs) := by
  unfold CanonicalListing
  infer_instance

def checkListing (g : Graph) : List Nat → Bool
  | u::v::xs => decide (g.CanonicalListing u v xs)
  | _ => false

theorem cycles_exact (g : Graph) (check : g.vertexListings.all g.checkListing = true) (c : List Nat) :
    c ∈ g.cycles ↔ ∃ u v xs, g.CanonicalListing u v xs ∧ g.ids (u::v::xs) = c := by
  constructor
  · rw [← to_ids]
    intro h
    obtain ⟨vs,hvs,rfl⟩ := List.mem_map.mp h
    have hc := List.all_eq_true.mp check _ hvs
    match vs with
    | [] | [_] => simp [checkListing] at hc
    | u::v::xs => exact ⟨u,v,xs,of_decide_eq_true hc,rfl⟩
  · rintro ⟨u,v,xs,h,rfl⟩
    exact enumeration_complete g _ _ _ h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_four_cycle_tables :
    [Hexagon.graph,LastWrite.graph,KLS.Sibling.graph,KLS.Petals.graph].all
      (fun g => g.vertexListings.all g.checkListing) = true := by decide +kernel

end AcyclicIndex.Graph
