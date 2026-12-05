import ShortestCycleCover.PhysicalCounts

namespace ShortestCycleCover.Graph
open Cubic

noncomputable def RingFamily.coordinates {G : Graph} (f : RingFamily G) (c : G.Cubic) (br : G.Bridgeless)
    (base : Fin f.n) : PentagonCoordinates G (Fin f.n) where
  indices := List.finRange f.n
  nodup := List.nodup_finRange _
  pent := f.mask
  distinct := f.masks
  family := f.family
  geometry := fun p _ => Classical.choose ((f.ports p).five_spokes (f.iso p).1 (f.outside p))
  port := fun p => (f.ports p).port
  samePort := fun p _ => (Classical.choose_spec ((f.ports p).five_spokes (f.iso p).1 (f.outside p))).1
  rim := fun p => (f.ring p).edge
  shape := f.shape
  rimShape := f.rim_shape c
  neighbors := f.neighbors
  links := f.links base
  crossing := G.edges.filter f.cross
  outside := f.outsideEdges
  capacity := f.capacity c
  five := fun p _ => f.five_ends c base p
  portShape := f.port_types c base
  neighbor := fun _ _ _ _ h => f.neighbor_of_shape c h
  uniqueNeighbor := fun _ _ _ _ _ _ h k => f.unique_neighbor_of_shape c h k
  vertices := f.vertex_types c br
  allPorts := f.ports_perm c base
  allExterior := f.exterior_perm c br
  linkShape := fun e he => (f.link_kind e).mp (List.mem_filter.mp (f.link_edges base ▸ he)).2
  outsideShape := fun e he => (f.out_kind e).mp (List.mem_filter.mp (f.out_edges ▸ he)).2

/-- On every cyclically four-edge-connected bridgeless cubic multigraph
    the explicit tilted fractional matching gives the improved coefficient.
    Only the matching-polytope theorem and the original factor-cover theorem
    enter as published inputs. -/
theorem cyclic_four_bound (ed : Edmonds) (lk : Lukotka19) (G : Graph) (c : G.Cubic)
    (br : G.Bridgeless) (cyclic : G.CyclicallyFourEdgeConnected) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (3877/2475)*(G.m:Rat) := by
  obtain ⟨f⟩ := ordered_pentagons c br cyclic
  by_cases existsPent : 0<f.n
  · exact cyclic_four_from_coordinates (f.coordinates c br ⟨0,existsPent⟩) ed lk c br (cyclic_trivial_three c cyclic)
  · apply sparse_pentagon_cubic ed lk G c br ((List.finRange f.n).map f.mask) f.masks f.family
    simp only [List.length_map,List.length_finRange]; omega

end ShortestCycleCover.Graph
