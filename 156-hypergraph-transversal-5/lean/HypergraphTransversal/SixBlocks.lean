import HypergraphTransversal.Examples
import HypergraphTransversal.ComponentDefs

namespace HypergraphTransversal

/-- Label the nine vertices of a copy of the three pairwise unions of triples. -/
structure SBBlock (n : Nat) where
  f : Fin 9 → Fin n
  inj : ∀ {i j}, f i = f j → i = j

namespace SBBlock

def vertices (B : SBBlock n) := (List.finRange 9).map B.f

@[simp] theorem length_vertices (B : SBBlock n) : B.vertices.length = 9 := by
  simp [vertices]

theorem nodup_vertices (B : SBBlock n) : B.vertices.Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h eq => h (B.inj eq)))

@[simp] theorem mem_vertices (B : SBBlock n) (i) : B.f i ∈ B.vertices :=
  List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

def incident (H : Hypergraph n) (B : SBBlock n) :=
  H.edges.filter (fun e => B.vertices.any (fun v => v ∈ e))

theorem mem_incident {H : Hypergraph n} {B : SBBlock n} {e} :
    e ∈ incident H B ↔ e ∈ H.edges ∧ ∃ v ∈ B.vertices, v ∈ e := by
  simp [incident]

/-- Independently reorder the vertices of each source edge, the edges themselves,
    and the list of extra incident edges. The outer permutation counts occurrences. -/
def WithExtra (H : Hypergraph n) (B : SBBlock n) (extra : List (List (Fin n))) : Prop :=
  ∃ repr : List (Fin 9) → List (Fin n),
    (∀ e ∈ sb.edges, (repr e).Perm (e.map B.f)) ∧
    (incident H B).Perm (extra ++ sb.edges.map repr)

def Isolated (H : Hypergraph n) (B : SBBlock n) : Prop := WithExtra H B []
def OneAttached (H : Hypergraph n) (B : SBBlock n) : Prop := ∃ e, WithExtra H B [e]

private theorem count_incident {H : Hypergraph n} {B : SBBlock n} {v} (hv : v ∈ B.vertices) :
    degree H v = (incident H B).countP (fun e => v ∈ e) := by
  unfold degree incident
  rw [List.countP_filter]
  apply List.countP_congr
  intro e _
  simp only [Bool.and_eq_true, decide_eq_true_eq,List.any_eq_true]
  exact ⟨fun h => ⟨h,v,hv,h⟩, And.left⟩

private theorem image_mem {B : SBBlock n} {i : Fin 9} {e : List (Fin 9)} :
    B.f i ∈ e.map B.f ↔ i ∈ e := by
  constructor
  · intro hm
    obtain ⟨j,hj,h⟩ := List.mem_map.mp hm
    rwa [← B.inj h]
  · intro hm
    exact List.mem_map.mpr ⟨i,hm,rfl⟩

theorem degree_withExtra {H : Hypergraph n} {B : SBBlock n} {extra}
    (h : WithExtra H B extra) {v} (hv : v ∈ B.vertices) :
    degree H v = extra.countP (fun e => v ∈ e) + 2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  obtain ⟨repr,hrepr,hincident⟩ := h
  rw [count_incident (B.mem_vertices i), hincident.countP_eq _,List.countP_append,List.countP_map]
  apply congrArg (fun x : Nat => extra.countP (fun e => decide (B.f i ∈ e)) + x)
  have heq : sb.edges.countP ((fun e => decide (B.f i ∈ e)) ∘ repr) = degree sb i := by
    apply List.countP_congr
    intro e he
    simpa [Function.comp_def] using ((hrepr e he).mem_iff.trans image_mem)
  rw [heq]
  exact (by decide : ∀ i : Fin 9, degree sb i = 2) i

theorem degree_isolated {H : Hypergraph n} {B : SBBlock n}
    (h : Isolated H B) {v} (hv : v ∈ B.vertices) : degree H v = 2 := by
  simpa using degree_withExtra h hv

theorem degree_oneAttached {H : Hypergraph n} {B : SBBlock n}
    (h : OneAttached H B) {v} (hv : v ∈ B.vertices) : degree H v = 2 ∨ degree H v = 3 := by
  obtain ⟨e,he⟩ := h
  have hd := degree_withExtra he hv
  by_cases hm : v ∈ e <;> simp [hm] at hd <;> simp [hd]

theorem isolated_closed {H : Hypergraph n} {B : SBBlock n} (h : Isolated H B)
    {e} (he : e ∈ incident H B) : e ⊆ B.vertices := by
  obtain ⟨repr,hrepr,hincident⟩ := h
  have hm := hincident.mem_iff.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  intro v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ((hrepr a ha).mem_iff.mp hv)
  exact B.mem_vertices i

theorem cover_isolated {H : Hypergraph n} {B : SBBlock n} (h : Isolated H B) :
    ∃ T : List (Fin n), T.Nodup ∧ T.length = 2 ∧
      ∀ e ∈ incident H B, ∃ v ∈ T, v ∈ e := by
  obtain ⟨repr,hrepr,hincident⟩ := h
  obtain ⟨T,ht,hc,hsize⟩ := sb_tau.1
  refine ⟨T.map B.f,List.pairwise_map.mpr (ht.imp fun h eq => h (B.inj eq)),by simpa using hsize,?_⟩
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (hincident.mem_iff.mp he)
  obtain ⟨v,hv,he'⟩ := hc a ha
  exact ⟨B.f v,List.mem_map.mpr ⟨v,hv,rfl⟩,(hrepr a ha).mem_iff.mpr (image_mem.mpr he')⟩

theorem closed_isolated {H : Hypergraph n} {B : SBBlock n} (h : Isolated H B) :
    Closed H (fun x => x ∈ B.vertices) := by
  intro e he x hx y hy hxb
  exact isolated_closed h (mem_incident.mpr ⟨he,x,hxb,hx⟩) hy

theorem active_isolated {H : Hypergraph n} {B : SBBlock n} (h : Isolated H B) {v}
    (hv : v ∈ B.vertices) : Active H v := by
  have hd : 0 < degree H v := by rw [degree_isolated h hv]; decide
  simpa [degree,Active] using hd

theorem isolated_share_edge {H : Hypergraph n} {B : SBBlock n} (h : Isolated H B)
    {x y} (hx : x ∈ B.vertices) (hy : y ∈ B.vertices) :
    ∃ e ∈ H.edges, x ∈ e ∧ y ∈ e := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  obtain ⟨e,he,hi,hj⟩ :=
    (by decide : ∀ i j : Fin 9, ∃ e ∈ sb.edges, i ∈ e ∧ j ∈ e) i j
  obtain ⟨repr,hrepr,hincident⟩ := h
  have hr : repr e ∈ incident H B :=
    hincident.mem_iff.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
  exact ⟨repr e,(mem_incident.mp hr).1,(hrepr e he).mem_iff.mpr (image_mem.mpr hi),
    (hrepr e he).mem_iff.mpr (image_mem.mpr hj)⟩

theorem isolated_overlap_same {H : Hypergraph n} {B C : SBBlock n} {v}
    (hb : Isolated H B) (hc : Isolated H C)
    (hvb : v ∈ B.vertices) (hvc : v ∈ C.vertices) :
    ∀ x, x ∈ B.vertices ↔ x ∈ C.vertices := by
  intro x
  constructor
  · intro hxb
    obtain ⟨e,he,hv,hx⟩ := isolated_share_edge hb hvb hxb
    exact closed_isolated hc e he v hv x hx hvc
  · intro hxc
    obtain ⟨e,he,hv,hx⟩ := isolated_share_edge hc hvc hxc
    exact closed_isolated hb e he v hv x hx hvb

def eraseEdge (H : Hypergraph n) (e : List (Fin n)) : Hypergraph n :=
  ⟨H.edges.erase e, fun f hf => H.nodup f (List.mem_of_mem_erase hf)⟩

private theorem incident_erase (H : Hypergraph n) (B : SBBlock n) (e : List (Fin n)) :
    incident (eraseEdge H e) B = (incident H B).erase e := List.erase_filter.symm

/-- Deleting a single incident indexed edge leaves the copy as an isolated component. -/
theorem oneAttached_iff_erase {H : Hypergraph n} {B : SBBlock n} :
    OneAttached H B ↔ ∃ e ∈ incident H B, Isolated (eraseEdge H e) B := by
  constructor
  · rintro ⟨e,repr,hrepr,perm⟩
    refine ⟨e,perm.mem_iff.mpr (by simp),repr,hrepr,?_⟩
    rw [incident_erase]
    simpa using perm.erase e
  · rintro ⟨e,he,repr,hrepr,perm⟩
    rw [incident_erase] at perm
    exact ⟨e,repr,hrepr,(List.perm_cons_erase he).trans (perm.cons e)⟩

def identityBlock : SBBlock 9 := ⟨id, fun h => h⟩

theorem sb_isolated : Isolated sb identityBlock := by
  refine ⟨id,?_,?_⟩
  · intro e _
    simp [identityBlock]
  · change (incident sb identityBlock).Perm ([] ++ sb.edges.map id)
    have h : incident sb identityBlock = sb.edges := by decide
    simp [h]

end SBBlock
end HypergraphTransversal
