import CrossingVariants.Paths
namespace CrossingVariants

/-- Each original incidence is assigned to exactly one copy of its vertex.
The copy labels may, for example, be its position in cyclic order divided by Δ. -/
def splitAdj (adj : α → α → Prop) (block : α → α → Nat) (u v : α × Nat) :=
  adj u.1 v.1 ∧ block u.1 v.1 = u.2 ∧ block v.1 u.1 = v.2

def NoFourCycle (adj : α → α → Prop) :=
  ∀ u v, u ≠ v → ∀ i j, adj u i → adj v i → adj u j → adj v j → i=j

theorem split_no_four_cycle {adj : α → α → Prop} (h : NoFourCycle adj) (block : α → α → Nat) :
    NoFourCycle (splitAdj adj block) := by
  intro u v uv i j ui vi uj vj
  have diff : u.1 ≠ v.1 := by
    intro same; apply uv; apply Prod.ext same
    calc
      u.2 = block u.1 i.1 := ui.2.1.symm
      _ = block v.1 i.1 := by rw [same]
      _ = v.2 := vi.2.1
  have middle := h _ _ diff _ _ ui.1 vi.1 uj.1 vj.1
  exact Prod.ext middle (by rw [← ui.2.2,← uj.2.2,middle])

/-- Pairs of positions in increasing order. Earlier/later is only an
enumeration convention for the unordered edges of the path graph. -/
def wedges : List α → List (α × α)
  | [] => []
  | v::vs => vs.map (fun w => (v,w)) ++ wedges vs

theorem wedges_length (vs : List α) : (wedges vs).length = wedge vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [wedges,wedge,ih,Nat.add_comm]

theorem wedge_distinct {vs : List α} (nd : vs.Nodup) {e} (he : e ∈ wedges vs) : e.1 ≠ e.2 := by
  induction vs with
  | nil => simp [wedges] at he
  | cons v vs ih =>
    obtain ⟨avoid,nd⟩ := List.nodup_cons.mp nd
    simp only [wedges,List.mem_append,List.mem_map] at he
    rcases he with ⟨w,hw,rfl⟩|hm
    · intro eq; change v=w at eq; exact avoid (eq ▸ hw)
    · exact ih nd hm

theorem wedge_members (ls : List α) {e} (he : e ∈ wedges ls) : e.1 ∈ ls ∧ e.2 ∈ ls := by
  induction ls with
  | nil => simp [wedges] at he
  | cons x ls ih =>
    simp only [wedges,List.mem_append,List.mem_map] at he
    rcases he with ⟨y,hy,rfl⟩|h
    · simp [hy]
    · have := ih h; grind

theorem wedge_once {vs : List α} (nd : vs.Nodup) : (wedges vs).Nodup := by
  induction vs with
  | nil => simp [wedges]
  | cons x ls ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rw [wedges,List.nodup_append]
    refine ⟨nd.map (fun w => (x,w)) (fun _ _ ne eq => ne (Prod.mk.inj eq).2),ih nd,?_⟩
    intro e he other hm eq
    subst other
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp he
    exact out (wedge_members ls hm).1

theorem wedge_no_reverse {vs : List α} (nd : vs.Nodup) {x y : α}
    (xy : (x,y) ∈ wedges vs) : (y,x) ∉ wedges vs := by
  induction vs with
  | nil => simp [wedges] at xy
  | cons a vs ih =>
    obtain ⟨avoid,tail⟩ := List.nodup_cons.mp nd
    intro rev
    simp only [wedges,List.mem_append,List.mem_map,Prod.mk.injEq] at xy rev
    rcases xy with ⟨w,hw,rfl,rfl⟩|later
    · rcases rev with ⟨v,hv,eq,_⟩|rest
      · exact avoid (eq ▸ hw)
      · exact avoid (wedge_members _ rest).2
    · rcases rev with ⟨w,_,rfl,rfl⟩|rest
      · exact avoid (wedge_members _ later).2
      · exact ih tail later rest

def incidenceBlocks (D : Nat) (vs : List α) :=
  (List.range (vs.length/D)).map (fun b => (vs.drop (b*D)).take D) ++ [vs.drop (vs.length/D*D)]

theorem full_block_size {D h b : Nat} (hb : b < h/D) (vs : List α) (len : vs.length = h) :
    ((vs.drop (b*D)).take D).length = D := by
  rw [List.length_take,List.length_drop,len]
  have low := Nat.mul_le_mul_right D (show b+1 ≤ h/D by omega)
  rw [Nat.add_mul,Nat.one_mul] at low
  have high := Nat.div_mul_le_self h D
  omega

theorem block_wedge_count (D : Nat) (vs : List α) :
    total (incidenceBlocks D vs) (fun block => ((wedges block).length : Q)) =
      ((vs.length/D : Nat) : Q)*(wedge D : Q)+(wedge (vs.length%D) : Q) := by
  let full := (List.range (vs.length/D)).map (fun b => (vs.drop (b*D)).take D)
  have size' (block) (hb : block ∈ full) : block.length = D := by
    dsimp only [full] at hb
    obtain ⟨b,hin,eq⟩ := List.mem_map.mp hb
    rw [← eq]
    exact full_block_size (List.mem_range.mp hin) vs rfl
  have H := total_congr full (f := fun block => ((wedges block).length : Q)) (g := fun _ => (wedge D : Q))
    (fun block hb => by rw [wedges_length,size' block hb])
  rw [total_const] at H
  have len : (vs.drop (vs.length/D*D)).length = vs.length%D := by
    rw [List.length_drop]
    have := Nat.mod_add_div vs.length D; rw [Nat.mul_comm D] at this; omega
  change total (full ++ [_]) _ = _
  have split (l r : List (List α)) (f : List α → Q) : total (l++r) f = total l f+total r f := by
    simp only [total,List.map_append,List.sum_append]
  rw [split,H,total_cons,total_nil,wedges_length,len]
  simp [full,Rat.add_zero]

theorem path_graph_edge_count (vertices : List α) (neighbors : α → List β) (D : Nat) :
    total vertices (fun v => total (incidenceBlocks D (neighbors v)) (fun block => ((wedges block).length : Q))) =
    pathCount (vertices.map fun v => (neighbors v).length) D := by
  rw [total_congr vertices (fun v _ => block_wedge_count D (neighbors v))]
  simp only [pathCount,total,List.map_map,Function.comp_def]

theorem path_graph_vertex_count (vertices : List α) (neighbors : α → List β) (D : Nat) :
    total vertices (fun v => ((incidenceBlocks D (neighbors v)).length : Q)) =
    vertices.length + blocks (vertices.map fun v => (neighbors v).length) D := by
  induction vertices with
  | nil => simp [blocks,Rat.add_zero]
  | cons v vs ih =>
    simp only [total_cons,List.length_cons,incidenceBlocks,List.length_append,List.length_map,List.length_range,
      List.length_cons,List.length_nil] at *
    change _ = _ + ((((neighbors v).length / D : Nat) : Q)+blocks (vs.map fun v => (neighbors v).length) D)
    grind
end CrossingVariants
