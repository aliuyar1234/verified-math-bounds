import HypergraphTransversal.SixBlocks
import HypergraphTransversal.SixCounting

namespace HypergraphTransversal

namespace Six

def Packed (P : SBBlock n → Prop) (b : Nat) : Prop :=
  ∃ blocks : List (SBBlock n), blocks.length = b ∧
    (blocks.flatMap SBBlock.vertices).Nodup ∧ ∀ B ∈ blocks, P B

noncomputable def blockNumber (P : SBBlock n → Prop) := packingMaximum n (Packed P)

/-- Distinct isolated copies are different connected components. Taking the maximum
    over vertex-disjoint representatives counts each component once. -/
noncomputable def sbCount (H : Hypergraph n) := blockNumber (SBBlock.Isolated H)

/-- Each chosen nine-point subgraph has exactly one additional incident edge. -/
noncomputable def sbOne (H : Hypergraph n) := blockNumber (SBBlock.OneAttached H)

private theorem packed_zero (P : SBBlock n → Prop) : Packed P 0 := by
  exact ⟨[],rfl,by simp,by simp⟩

theorem packed_size {P : SBBlock n → Prop} (h : Packed P j) : 9*j ≤ n := by
  obtain ⟨blocks,rfl,hd,_⟩ := h
  have hh := hd.length_le_of_subset (l₂ := List.finRange n) (fun {_} _ => List.mem_finRange _)
  rw [flatten_length_nine blocks SBBlock.vertices (fun _ _ => SBBlock.length_vertices _),
    List.length_finRange] at hh
  exact hh

theorem blockNumber_spec (P : SBBlock n → Prop) :
    Packed P (blockNumber P) ∧ ∀ j, Packed P j → j ≤ blockNumber P := by
  obtain ⟨hp,hm⟩ := packingMaximum_spec (packed_zero P) n
  exact ⟨hp,fun j h => hm j (by have := packed_size h; omega) h⟩

/-- The maximum packing lists every isolated SB component, once up to relabeling. -/
theorem sbCount_components (H : Hypergraph n) :
    ∃ blocks : List (SBBlock n), blocks.length = sbCount H ∧
      (blocks.flatMap SBBlock.vertices).Nodup ∧ (∀ B ∈ blocks, SBBlock.Isolated H B) ∧
      ∀ C, SBBlock.Isolated H C → ∃ B ∈ blocks, ∀ v, v ∈ B.vertices ↔ v ∈ C.vertices := by
  obtain ⟨⟨blocks,hlen,hn,hp⟩,hmax⟩ := blockNumber_spec (SBBlock.Isolated H)
  refine ⟨blocks,hlen,hn,hp,?_⟩
  intro C hc
  by_cases hit : ∃ v ∈ C.vertices, v ∈ blocks.flatMap SBBlock.vertices
  · obtain ⟨v,hv,hr⟩ := hit
    obtain ⟨B,hB,hv'⟩ := List.mem_flatMap.mp hr
    exact ⟨B,hB,SBBlock.isolated_overlap_same (hp B hB) hc hv' hv⟩
  · have bigger : Packed (SBBlock.Isolated H) (blocks.length+1) := by
      refine ⟨C::blocks,rfl,?_,?_⟩
      · change (C.vertices ++ blocks.flatMap SBBlock.vertices).Nodup
        exact List.nodup_append.mpr ⟨C.nodup_vertices,hn,fun v hv w hw he => hit ⟨v,hv,he ▸ hw⟩⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hc
        · exact hp B hB
    have := hmax _ bigger
    omega

theorem sb_exception_counts : sbCount sb = 1 ∧ sbOne sb = 0 := by
  have single : Packed (SBBlock.Isolated sb) 1 :=
    ⟨[SBBlock.identityBlock],rfl,by simpa using SBBlock.identityBlock.nodup_vertices,
      by simpa using SBBlock.sb_isolated⟩
  have specs := blockNumber_spec (SBBlock.Isolated sb)
  have lower := specs.2 1 single
  have upper := packed_size specs.1
  constructor
  · change blockNumber (SBBlock.Isolated sb) = 1
    omega
  · obtain ⟨bs,h,_,good⟩ := (blockNumber_spec (SBBlock.OneAttached sb)).1
    change blockNumber (SBBlock.OneAttached sb) = 0
    rw [← h]
    cases bs with
    | nil => rfl
    | cons B bs =>
      obtain ⟨e,repr,_,hm⟩ := good B (by simp)
      have he := hm.length_eq
      have hl := List.length_filter_le (fun e => B.vertices.any (fun v => v ∈ e)) sb.edges
      change (SBBlock.incident sb B).length ≤ 3 at hl
      simp only [List.length_append,List.length_cons,List.length_nil,List.length_map] at he
      change (SBBlock.incident sb B).length = 1+3 at he
      omega

theorem nine_sbOne_le (H : Hypergraph n) :
    9 * sbOne H ≤ 2 * classCount H 2 + classCount H 3 := by
  obtain ⟨B,h,hd,hp⟩ := (blockNumber_spec (SBBlock.OneAttached H)).1
  change 9 * blockNumber (SBBlock.OneAttached H) ≤ _
  rw [← h]
  exact packed_credit H B _ (fun x _ => x.length_vertices) hd
    (fun x hx _ hv => SBBlock.degree_oneAttached (hp _ hx) hv)

theorem sbCount_zero {H : Hypergraph n} (hn : ¬∃ B, SBBlock.Isolated H B) : sbCount H = 0 := by
  obtain ⟨B,h,_,hp⟩ := (blockNumber_spec (SBBlock.Isolated H)).1
  change blockNumber (SBBlock.Isolated H) = 0
  rw [← h]
  cases B with
  | nil => rfl
  | cons x xs => exact False.elim (hn ⟨x,hp x (by simp)⟩)

theorem isolated_component {H : Hypergraph n} (hu : Uniform H 6)
    (connected : Connected H) (B : SBBlock n) (h : SBBlock.Isolated H B) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ 252*T.length ≤ potential H weight := by
  have allmem : ∀ v, v ∈ B.vertices := by
    rcases connected.1.2 _ (SBBlock.closed_isolated h) with ha | hn
    · exact fun v => ha v (connected.2 v)
    · have hfalse := hn (B.f 0) (connected.2 _) (B.mem_vertices 0)
      contradiction
  have n9 : n = 9 := by
    have h1 := (List.nodup_finRange n).length_le_of_subset (l₂ := B.vertices) (fun {v} _ => allmem v)
    have h2 := B.nodup_vertices.length_le_of_subset (l₂ := List.finRange n) (fun {_} _ => List.mem_finRange _)
    simp only [List.length_finRange,SBBlock.length_vertices] at h1 h2
    omega
  have hw : potential H weight = 504 := by
    change mass (List.finRange n) (fun v => weight (degree H v)) = _
    rw [mass_congr _ (fun v _ => congrArg weight (SBBlock.degree_isolated h (allmem v))),
      mass_const,List.length_finRange,n9]
    decide
  obtain ⟨T,ht,hsize,hc⟩ := SBBlock.cover_isolated h
  refine ⟨T,ht,?_,by rw [hsize,hw]; decide⟩
  intro e he
  have hne : e ≠ [] := by intro hem; have := hu e he; simp [hem] at this
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil e hne
  exact hc e (SBBlock.mem_incident.mpr ⟨he,v,allmem v,hv⟩)

end Six

end HypergraphTransversal
