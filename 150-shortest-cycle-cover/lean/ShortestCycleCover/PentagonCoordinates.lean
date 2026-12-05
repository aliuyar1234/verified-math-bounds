import ShortestCycleCover.PortCover

namespace ShortestCycleCover.Graph
open Cubic

/-- An unweighted incidence description, prior to choosing any centers.
    The two endpoint lists attach each genuine link to its two ends. -/
structure PentagonCoordinates (G : Graph) (P : Type) [DecidableEq P] where
  indices : List P
  nodup : indices.Nodup
  pent : P → G.Mask
  distinct : (indices.map pent).Nodup
  family : ∀ F, F ∈ indices.map pent ↔ G.IsolatedPentagon F
  geometry : ∀ p ∈ indices, FiveSpokes G (pent p)
  port : P → Fin 5 → G.Edge
  samePort : ∀ p h, (geometry p h).port=port p
  rim : P → Fin 5 → G.Edge
  shape : G.Edge → PortEdge P G.Vertex
  rimShape : ∀ p i, shape (rim p i)=.rim p i
  neighbors : P → List G.Vertex
  links : List (G.Edge×(P×P))
  crossing : List G.Edge
  outside : List (G.Edge×(G.Vertex×G.Vertex))
  capacity : ∀ v, (outerUsers indices neighbors v).length+endpointUses (outside.map Prod.snd) v ≤ 3
  five : ∀ p ∈ indices, (neighbors p).length+endpointUses (links.map Prod.snd) p=5
  portShape : ∀ p i, (∃ o, shape (port p i)=.spoke p i o) ∨
    (shape (port p i)=.link ∧ ∃ uv ∈ links.map Prod.snd, p=uv.1 ∨ p=uv.2)
  neighbor : ∀ e p i v, shape e=.spoke p i v → v ∈ neighbors p
  uniqueNeighbor : ∀ e f p i j v, shape e=.spoke p i v → shape f=.spoke p j v → e=f
  vertices : ∀ v,
    (∃ p i, (G.edges.filter (G.endParity v)).Perm [port p i,rim p i,rim p (prev i)]) ∨
    (∃ a b c, (G.edges.filter (G.endParity v)).Perm [a,b,c] ∧
      (∀ e ∈ [a,b,c], shape e=.exterior ∨ ∃ p i, shape e=.spoke p i v) ∧
      (∀ e ∈ [a,b,c], shape e=.exterior → ∃ uv ∈ outside.map Prod.snd, v=uv.1 ∨ v=uv.2))
  allPorts : (indices.flatMap (fun p => (List.finRange 5).map (port p))).Perm
    (links.map Prod.fst++links.map Prod.fst++crossing)
  allExterior : ((G.vertices.filter (fun v => !G.pentagonRegion (indices.map pent) v)).flatMap
    (fun v => G.edges.filter (G.endParity v))).Perm (crossing++outside.map Prod.fst++outside.map Prod.fst)
  linkShape : ∀ e ∈ links.map Prod.fst, shape e=.link
  outsideShape : ∀ e ∈ outside.map Prod.fst, shape e=.exterior

theorem separate_members {P V : Type} (ports : P → List V) (ys : List P)
    (apart : ys.Pairwise (fun a b => ∀ v ∈ ports a, v ∉ ports b))
    (p q : P) (hp : p ∈ ys) (hq : q ∈ ys) (v : V) (pv : v ∈ ports p) (qv : v ∈ ports q) : p=q := by
  induction ys with
  | nil => simp at hp
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp hp with pa|pt <;> rcases List.mem_cons.mp hq with qa|qt
    · exact pa.trans qa.symm
    · exact False.elim (head q qt v (pa ▸ pv) qv)
    · exact False.elim (head p pt v (qa ▸ qv) pv)
    · exact ih tail pt qt

theorem PentagonCoordinates.choose_chart {G : Graph} {P : Type} [DecidableEq P] (d : PentagonCoordinates G P) :
    ∃ (x : PortChart G P) (z : PortIncidences G P x),
      z.indices.length ≤ 2*z.links.length+4*z.outside.length+11*(z.indices.filter x.center).length := by
  let L := d.links.map Prod.snd
  let O := d.outside.map Prod.snd
  let bins := spoiledBuckets d.indices d.neighbors L O
  have linkBucket (uv : P×P) (mem : uv ∈ L) : [uv.1,uv.2] ∈ bins :=
    List.mem_append_left _ (List.mem_map.mpr ⟨uv,mem,rfl⟩)
  have outBucket (uv : G.Vertex×G.Vertex) (mem : uv ∈ O) :
      outerUsers d.indices d.neighbors uv.1 ++ outerUsers d.indices d.neighbors uv.2 ∈ bins :=
    List.mem_append_right _ (List.mem_map.mpr ⟨uv,mem,rfl⟩)
  have five (p : P) (hp : p ∈ d.indices) (clean : ∀ bin ∈ bins, p ∉ bin) : (d.neighbors p).length=5 := by
    have zero : endpointUses L p=0 := by
      apply nsum_zero; intro uv huv
      have off := clean _ (linkBucket uv huv)
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at off
      simp [Ne.symm off.1,Ne.symm off.2]
    have h := d.five p hp; change _+endpointUses L p=5 at h; omega
  obtain ⟨ys,inc,clean,apart,size⟩ := clean_center_selection d.indices d.nodup d.neighbors L O d.capacity five
  let center := fun p => decide (p ∈ ys)
  have ps (p : P) (i : Fin 5) : (∃ o, d.shape (d.port p i)=.spoke p i o) ∨
      center p=false ∧ d.shape (d.port p i)=.link := by
    rcases d.portShape p i with sp|⟨link,uv,huv,endpt⟩
    · exact Or.inl sp
    · refine Or.inr ⟨decide_eq_false ?_,link⟩; intro picked
      exact clean p picked _ (linkBucket uv huv) (by rcases endpt with h|h <;> simp [h])
  let t := fun e => portEnd center (d.shape e)
  have stars (v : G.Vertex) : (∃ p i, (G.edges.filter (G.endParity v)).Perm [d.port p i,d.rim p i,d.rim p (prev i)]) ∨
      (∃ a b c, (G.edges.filter (G.endParity v)).Perm [a,b,c] ∧
        (∀ e ∈ [a,b,c], d.shape e=.exterior ∨ ∃ p i, d.shape e=.spoke p i v) ∧
        (t a).chosen.toNat+(t b).chosen.toNat+(t c).chosen.toNat≤1 ∧
        ((t a=.high ∨ t b=.high ∨ t c=.high) → t a≠.exterior ∧ t b≠.exterior ∧ t c≠.exterior)) := by
    rcases d.vertices v with inner|⟨a,b,c,star,types,outer⟩
    · exact Or.inl inner
    · have nd : [a,b,c].Nodup := star.nodup_iff.mp (List.filter_sublist.nodup (List.nodup_finRange _))
      have neq : a≠b ∧ a≠c ∧ b≠c := by simp [List.nodup_cons] at nd; exact ⟨nd.1.1,nd.1.2,nd.2⟩
      have picked (e : G.Edge) (he : e ∈ [a,b,c]) (hit : (t e).chosen=true) :
          ∃ p ∈ ys, ∃ i, d.shape e=.spoke p i v := by
        rcases types e he with ex|⟨p,i,h⟩
        · simp [t,ex,portEnd,SpokeEnd.chosen] at hit
        · by_cases sel : p ∈ ys
          · exact ⟨p,sel,i,h⟩
          · simp [t,h,portEnd,center,sel,SpokeEnd.chosen] at hit
      have exclude (e f : G.Edge) (he : e ∈ [a,b,c]) (hf : f ∈ [a,b,c]) (ne : e≠f)
          (be : (t e).chosen=true) (bf : (t f).chosen=true) : False := by
        obtain ⟨p,hp,i,hi⟩ := picked e he be; obtain ⟨q,hq,j,hj⟩ := picked f hf bf
        have eq := separate_members d.neighbors ys apart p q hp hq v (d.neighbor _ _ _ _ hi) (d.neighbor _ _ _ _ hj)
        subst q; exact ne (d.uniqueNeighbor _ _ _ _ _ _ hi hj)
      have ex₁ := exclude a b (by simp) (by simp) neq.1
      have ex₂ := exclude a c (by simp) (by simp) neq.2.1
      have ex₃ := exclude b c (by simp) (by simp) neq.2.2
      have count : (t a).chosen.toNat+(t b).chosen.toNat+(t c).chosen.toNat≤1 := by
        cases ea : (t a).chosen <;> cases eb : (t b).chosen <;> cases ec : (t c).chosen <;> simp_all
      have fresh (e f : G.Edge) (he : e ∈ [a,b,c]) (hf : f ∈ [a,b,c]) (high : t e=.high) : t f≠.exterior := by
        obtain ⟨p,hp,i,hi⟩ := picked e he (by rw [high]; rfl)
        rcases types f hf with ext|⟨q,j,sp⟩
        · obtain ⟨uv,hUv,endpt⟩ := outer f hf ext
          have uses : p ∈ outerUsers d.indices d.neighbors v := List.mem_filter.mpr ⟨inc.subset hp,decide_eq_true (d.neighbor _ _ _ _ hi)⟩
          have bad := clean p hp _ (outBucket uv hUv)
          exact False.elim (bad (by rcases endpt with eq|eq <;> subst v
                                    · exact List.mem_append_left _ uses
                                    · exact List.mem_append_right _ uses))
        · cases sc : center q <;> by_cases low : j.val<2 <;> simp [t,portEnd,sp,sc,low]
      refine Or.inr ⟨a,b,c,star,types,count,?_⟩
      rintro (ha|hb|hc)
      · exact ⟨fresh a a (by simp) (by simp) ha,fresh a b (by simp) (by simp) ha,fresh a c (by simp) (by simp) ha⟩
      · exact ⟨fresh b a (by simp) (by simp) hb,fresh b b (by simp) (by simp) hb,fresh b c (by simp) (by simp) hb⟩
      · exact ⟨fresh c a (by simp) (by simp) hc,fresh c b (by simp) (by simp) hc,fresh c c (by simp) (by simp) hc⟩
  let x : PortChart G P := ⟨center,d.shape,d.port,d.rim,d.rimShape,ps,stars⟩
  let z : PortIncidences G P x := {
    indices := d.indices, pent := d.pent, distinct := d.distinct, family := d.family
    geometry := d.geometry, ports := d.samePort
    links := d.links.map Prod.fst, crossing := d.crossing, outside := d.outside.map Prod.fst
    exteriorVertices := _, vertexPartition := rfl
    allPorts := d.allPorts, allExterior := d.allExterior, linkShape := d.linkShape, outsideShape := d.outsideShape }
  have perm : (d.indices.filter center).Perm ys := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup d.nodup) (inc.nodup d.nodup)).mpr
    intro p; simp [center]; exact fun hp => inc.subset hp
  refine ⟨x,z,?_⟩
  change d.indices.length ≤ 2*(d.links.map Prod.fst).length+4*(d.outside.map Prod.fst).length+11*(d.indices.filter center).length
  simpa only [L,O,List.length_map,perm.length_eq] using size

theorem cyclic_four_from_coordinates {G : Graph} {P : Type} [DecidableEq P] (d : PentagonCoordinates G P)
    (ed : Edmonds) (lk : Lukotka19) (c : G.Cubic) (br : G.Bridgeless) (tri : G.TrivialThreeCuts) :
    ∃ C : G.Cover, IsShortest C ∧ (C.length:Rat) ≤ (3877/2475)*(G.m:Rat) := by
  obtain ⟨x,z,centers⟩ := d.choose_chart
  exact cyclic_four_from_ports x z ed lk c br tri centers

end ShortestCycleCover.Graph
