import ShortestCycleCover.PortWeights
import ShortestCycleCover.PentagonIncidence
import ShortestCycleCover.CenterSelection

namespace ShortestCycleCover.Graph
open Cubic

/-- Lists in the two permutations contain actual edge IDs, before any
    matching weight is assigned. Both endpoints of an interior link and
    both endpoints of an outside-outside edge occur in their respective lists. -/
structure PortIncidences (G : Graph) (P : Type) (x : PortChart G P) where
  indices : List P
  pent : P → G.Mask
  distinct : (indices.map pent).Nodup
  family : ∀ F, F ∈ indices.map pent ↔ G.IsolatedPentagon F
  geometry : ∀ p ∈ indices, FiveSpokes G (pent p)
  ports : ∀ p h, (geometry p h).port=x.port p
  links : List G.Edge
  crossing : List G.Edge
  outside : List G.Edge
  exteriorVertices : List G.Vertex
  vertexPartition : exteriorVertices=(G.vertices.filter (fun v => !G.pentagonRegion (indices.map pent) v))
  allPorts : (indices.flatMap (fun p => (List.finRange 5).map (x.port p))).Perm (links++links++crossing)
  allExterior : (exteriorVertices.flatMap (fun v => G.edges.filter (G.endParity v))).Perm (crossing++outside++outside)
  linkShape : ∀ e ∈ links, x.shape e=.link
  outsideShape : ∀ e ∈ outside, x.shape e=.exterior

theorem total_on_members (xs : List α) (f : α → Rat) (k : Rat) (eq : ∀ a ∈ xs, f a=k) :
    total xs f=k*(xs.length:Rat) := by
  rw [Rat.mul_comm k,← total_const]; exact congrArg List.sum (List.map_congr_left eq)

theorem PortIncidences.counts {G : Graph} {P : Type} {x : PortChart G P}
    (z : PortIncidences G P x) (c : G.Cubic) (br : G.Bridgeless) :
    20*z.indices.length+2*z.outside.length=3*G.n+2*z.links.length ∧
    5*z.indices.length+z.exteriorVertices.length=G.n ∧
    5*z.indices.length=2*z.links.length+z.crossing.length ∧
    3*z.exteriorVertices.length=z.crossing.length+2*z.outside.length := by
  let A := G.pentagonRegion (z.indices.map z.pent)
  have region := pentagon_region_size c _ z.distinct (fun F h => (z.family F).mp h)
  simp only [List.length_map] at region
  have partition : 5*z.indices.length+z.exteriorVertices.length=G.n := by
    rw [← region,z.vertexPartition]
    change (G.vertices.filter A).length+(G.vertices.filter (fun v => !A v)).length=G.n
    simp only [← nsum_bool,← nsum_add]
    have eq (v : G.Vertex) : (A v).toNat+(!A v).toNat=1 := by cases A v <;> rfl
    simp [eq,nsum_const,vertices]
  have starsize (v : G.Vertex) : (G.edges.filter (G.endParity v)).length=3 := by
    have d := crossing_star c br (fun _ => true) v
    rw [nsum_const] at d; have := c v; simp at d; omega
  have ports := z.allPorts.length_eq
  have outer := z.allExterior.length_eq
  have flat {α β : Type} (xs : List α) (f : α → List β) : (xs.flatMap f).length=nsum xs (fun a => (f a).length) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  simp only [flat,List.length_map,List.length_finRange,nsum_const,List.length_append] at ports
  simp only [flat,starsize,nsum_const,List.length_append] at outer
  exact ⟨by omega,partition,by omega,by omega⟩

def PortIncidences.spokeTotal {G : Graph} {P : Type} {x : PortChart G P} (_ : PortIncidences G P x) (p : P) :=
  total (List.finRange 5) (fun i => weight (x.role (x.port p i)))

theorem PortIncidences.weighted_spokes {G : Graph} {P : Type} {x : PortChart G P}
    (z : PortIncidences G P x) (c : G.Cubic) (br : G.Bridgeless) :
    total z.indices z.spokeTotal=(5/3)*(z.indices.length:Rat)-(4/15)*(z.links.length:Rat) := by
  let y := fun e => weight (x.role e)
  have link := total_on_members z.links y (1/5) (by
    intro e he; change weight (x.role e)=_; simp only [PortChart.role,z.linkShape e he,weight,WeightRole.units]; grind)
  have exterior := total_on_members z.outside y (1/3) (by
    intro e he; change weight (x.role e)=_; simp only [PortChart.role,z.outsideShape e he,weight,WeightRole.units]; grind)
  have a := total_perm z.allPorts y
  have b := total_perm z.allExterior y
  have star (v : G.Vertex) : total (G.edges.filter (G.endParity v)) y=1 := by
    rw [← total_filter]; exact x.vertex_sum v
  simp only [total_flatMap,total_map,total_append,link] at a
  simp only [total_flatMap,star,total_const,total_append,exterior] at b
  have sides := (z.counts c br).2.2
  have inside : 5*(z.indices.length:Rat)=2*(z.links.length:Rat)+(z.crossing.length:Rat) := by exact_mod_cast sides.1
  have outside : 3*(z.exteriorVertices.length:Rat)=(z.crossing.length:Rat)+2*(z.outside.length:Rat) := by exact_mod_cast sides.2
  change total z.indices z.spokeTotal=_ at a
  grind

theorem PortIncidences.center_saving {G : Graph} {P : Type} {x : PortChart G P}
    (z : PortIncidences G P x) (c : G.Cubic) (br : G.Bridgeless)
    (D : Distribution G.Mask) (valid : ∀ M ∈ D.outcomes, G.Matching M)
    (hy : ∀ e, D.mean (fun M => indicator (M e))=weight (x.role e)) :
    total z.indices (fun p => D.mean (fun M => indicator (selects (z.pent p) M))) ≤
      (z.indices.length:Rat)/6-(z.links.length:Rat)/15-((z.indices.filter x.center).length:Rat)/30 := by
  let π := fun p => D.mean (fun M => indicator (selects (z.pent p) M))
  have each (p : P) (h : p ∈ z.indices) :
      π p ≤ (1/4)*z.spokeTotal p+(-(1/4))+(-(1/30))*indicator (x.center p) := by
    obtain ⟨one,five⟩ := (z.geometry p h).probability c br D _ valid hy
    rw [z.ports p h] at one five
    change 4*π p+1 ≤ z.spokeTotal p at five
    cases hc : x.center p with
    | false => rw [show indicator false=0 from rfl]; grind
    | true =>
      have value (i : Fin 5) : weight (x.role (x.port p i))=((centerSpoke i:Int):Rat)/15 := by
        simp [weight,x.port_units,hc]
      have low := one 0; rw [value] at low
      change π p ≤ ((5:Int):Rat)/15 at low
      have total : z.spokeTotal p=37/15 := by
        unfold spokeTotal; simp only [value]
        change (5:Rat)/15+(5/15+(9/15+(9/15+(9/15+0))))=37/15; grind
      rw [total,show indicator true=1 from rfl]; push_cast at low; grind
  have combined := total_mono each
  simp only [total_add,total_scale,total_const,total_indicator,z.weighted_spokes c br] at combined
  change total z.indices π ≤ _
  grind

theorem cyclic_four_from_ports {G : Graph} {P : Type} (x : PortChart G P) (z : PortIncidences G P x)
    (ed : Edmonds) (lk : Lukotka19) (c : G.Cubic) (br : G.Bridgeless) (tri : G.TrivialThreeCuts)
    (centers : z.indices.length ≤ 2*z.links.length+4*z.outside.length+11*(z.indices.filter x.center).length) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (3877/2475)*(G.m:Rat) := by
  obtain ⟨D,support,marginal⟩ := x.matchings ed c br tri
  obtain ⟨C,shortest,cost⟩ := lukotka_mean lk G c br _ z.distinct z.family D support
  rw [total_map] at cost
  have gain := z.center_saving c br D (fun M hm => (support M hm).1) marginal
  have eq : 20*(z.indices.length:Rat)+2*(z.outside.length:Rat)=3*(G.n:Rat)+2*(z.links.length:Rat) := by
    exact_mod_cast (z.counts c br).1
  have cnt : (z.indices.length:Rat) ≤ 2*(z.links.length:Rat)+4*(z.outside.length:Rat)+11*((z.indices.filter x.center).length:Rat) := by
    exact_mod_cast centers
  have mean := pentagon_mean (z.indices.length:Rat) (z.links.length:Rat) (z.outside.length:Rat) (G.n:Rat)
    ((z.indices.filter x.center).length:Rat) _ (by grind) (by grind) gain
  exact ⟨C,shortest,cyclic_coefficient _ _ _ _ _ _ (by exact_mod_cast Nat.zero_le _)
    (by exact_mod_cast Nat.zero_le _) (by exact_mod_cast cubic_order c) mean cost⟩

end ShortestCycleCover.Graph
