import HypergraphTransversal.Defs

namespace HypergraphTransversal

/-- A fixed order for listing the members of an edge. -/
def canonicalEdge (e : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun x => x ∈ e)

@[simp] theorem mem_canonicalEdge {e : List (Fin n)} {x : Fin n} :
    x ∈ canonicalEdge e ↔ x ∈ e := by
  simp [canonicalEdge,List.mem_finRange]

/-- Relabel all vertices bijectively and reorder the indexed edges and their entries. -/
structure ModelIso (M : Hypergraph m) (H : Hypergraph n) where
  label : Fin m → Fin n
  injective : ∀ {x y}, label x = label y → x = y
  vertices : ((List.finRange m).map label).Perm (List.finRange n)
  edges : (M.edges.map (fun e => canonicalEdge (e.map label))).Perm (H.edges.map canonicalEdge)

variable {m n : Nat} {M : Hypergraph m} {H : Hypergraph n}

theorem ModelIso.label_mem (iso : ModelIso M H) {e : List (Fin m)} {x : Fin m} :
    iso.label x ∈ e.map iso.label ↔ x ∈ e := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    exact iso.injective he ▸ hy
  · exact List.mem_map_of_mem

theorem ModelIso.degree_eq (iso : ModelIso M H) (x) : degree M x = degree H (iso.label x) := by
  have eq := iso.edges.countP_eq (fun e => decide (iso.label x ∈ e))
  simp only [List.countP_map] at eq
  change M.edges.countP (fun e => decide (iso.label x ∈ canonicalEdge (e.map iso.label))) =
    H.edges.countP (fun e => decide (iso.label x ∈ canonicalEdge e)) at eq
  simpa only [mem_canonicalEdge,iso.label_mem,degree] using eq

theorem ModelIso.potential_eq (iso : ModelIso M H) (w : Nat → Nat) :
    potential M w = potential H w := by
  have eq := (iso.vertices.map (fun x => w (degree H x))).sum_nat
  simp only [List.map_map,Function.comp_def,← iso.degree_eq] at eq
  exact eq

theorem ModelIso.cover (iso : ModelIso M H) {T} (hc : IsTransversal M T) :
    IsTransversal H (T.map iso.label) := by
  intro e he
  have hm := iso.edges.mem_iff.mpr (List.mem_map_of_mem (f := canonicalEdge) he)
  obtain ⟨f,hf,heq⟩ := List.mem_map.mp hm
  obtain ⟨v,hv,hvf⟩ := hc f hf
  refine ⟨iso.label v,List.mem_map_of_mem hv,mem_canonicalEdge.mp ?_⟩
  rw [← heq]
  exact mem_canonicalEdge.mpr (List.mem_map_of_mem hvf)

theorem ModelIso.coverBound (iso : ModelIso M H) {q : Nat} {w : Nat → Nat}
    (h : ∃ T : List (Fin m), T.Nodup ∧ IsTransversal M T ∧ q*T.length ≤ potential M w) :
    ∃ T : List (Fin n), T.Nodup ∧ IsTransversal H T ∧ q*T.length ≤ potential H w := by
  obtain ⟨T,ht,hc,hb⟩ := h
  refine ⟨T.map iso.label, ht.map _ (fun _ _ hn he => hn (iso.injective he)),
    iso.cover hc,?_⟩
  simpa [← iso.potential_eq w] using hb

end HypergraphTransversal
