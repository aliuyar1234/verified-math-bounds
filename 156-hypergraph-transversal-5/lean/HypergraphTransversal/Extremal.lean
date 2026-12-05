import HypergraphTransversal.Examples

namespace HypergraphTransversal

/-- A rational upper bound a/b, written without division. -/
def BalancedBound (k a b : Nat) : Prop :=
  ∀ {n} (H : Hypergraph n), 0 < n → Uniform H k → H.edges.length = n →
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ b*T.length ≤ a*n

theorem balanced_five_lower {a b : Nat} (h : BalancedBound 5 a b) : 4*b ≤ 11*a := by
  obtain ⟨T,_,ht,hb⟩ := h z11 (by decide) z11_balanced.1 z11_balanced.2
  have he := Nat.mul_le_mul_left b (z11_tau.2 _ ht)
  simpa only [Nat.mul_comm] using Nat.le_trans he hb

theorem balanced_six_lower {a b : Nat} (h : BalancedBound 6 a b) : 4*b ≤ 13*a := by
  obtain ⟨T,_,ht,hb⟩ := h z13 (by decide) z13_balanced.1 z13_balanced.2
  have he := Nat.mul_le_mul_left b (z13_tau.2 _ ht)
  simpa only [Nat.mul_comm] using Nat.le_trans he hb

def dual (H : Hypergraph n) : Hypergraph H.edges.length :=
  ⟨(List.finRange n).map fun v =>
      (List.finRange H.edges.length).filter (fun i => decide (v ∈ H.edges.get i)), by
    intro e he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    exact (List.nodup_finRange _).filter _⟩

theorem dual_z11_tau : HasTau (dual z11) 4 := by
  letI : NeZero z11.edges.length := ⟨by decide⟩
  refine ⟨⟨[0,1,2,3],by decide,?_,rfl⟩,
    fun T => noCover_sound 3 (dual z11).edges T (by decide +kernel)⟩
  unfold IsTransversal
  decide

theorem dual_z13_tau : HasTau (dual z13) 4 := by
  letI : NeZero z13.edges.length := ⟨by decide⟩
  refine ⟨⟨[0,1,2,4],by decide,?_,rfl⟩,
    fun T => noCover_sound 3 (dual z13).edges T (by decide +kernel)⟩
  unfold IsTransversal
  decide

private def tag (n m : Nat) (i : Fin (n+m)) : Sum (Fin n) (Fin m) :=
  if h : i.val < n then .inl ⟨i.val,h⟩ else .inr ⟨i.val-n,by have := i.isLt; omega⟩

private theorem left_tag (v : Fin n) : tag n m (Fin.castAdd m v) = .inl v := by
  simp [tag,v.isLt]

private theorem right_tag (i : Fin m) : tag n m (Fin.natAdd n i) = .inr i := by
  simp [tag]

private def incidence (H : Hypergraph n) : Sum (Fin n) (Fin H.edges.length) →
    Sum (Fin n) (Fin H.edges.length) → Bool
  | .inl v,.inr i | .inr i,.inl v => decide (v ∈ H.edges.get i)
  | _,_ => false

def incidenceGraph (H : Hypergraph n) : SimpleGraph (n+H.edges.length) where
  adj v u := incidence H (tag _ _ v) (tag _ _ u)
  symm v u := by cases tag _ _ v <;> cases tag _ _ u <;> rfl
  loopless v := by cases tag _ _ v <;> rfl

private def leftPart : Sum α β → Option α
  | .inl x => some x
  | .inr _ => none

private def rightPart : Sum α β → Option β
  | .inl _ => none
  | .inr x => some x

private theorem parts_length (T : List (Sum α β)) :
    (T.filterMap leftPart).length + (T.filterMap rightPart).length = T.length := by
  induction T with
  | nil => rfl
  | cons z T ih => cases z <;> simp [leftPart,rightPart,List.filterMap_cons] <;> omega

/-- The selected points hit all indexed edges; the selected indices cover all points. -/
theorem incidence_domination_lower {H : Hypergraph n} {a b : Nat}
    (hH : HasTau H a) (hD : HasTau (dual H) b) {T}
    (hc : IsTotalDominating (incidenceGraph H) T) : a+b ≤ T.length := by
  let tags := T.map (tag n H.edges.length)
  have covers : IsTransversal H (tags.filterMap leftPart) := by
    intro e he
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
    obtain ⟨v,hv,hadj⟩ := hc (Fin.natAdd n i)
    change incidence H (tag _ _ (Fin.natAdd n i)) (tag _ _ v) = true at hadj
    rw [right_tag] at hadj
    cases h : tag n H.edges.length v with
    | inr j => simp [h,incidence] at hadj
    | inl x =>
      refine ⟨x,List.mem_filterMap.mpr ⟨.inl x,List.mem_map.mpr ⟨v,hv,h⟩,rfl⟩,?_⟩
      simpa [h,incidence] using hadj
  have coversDual : IsTransversal (dual H) (tags.filterMap rightPart) := by
    intro e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨v,hv,hadj⟩ := hc (Fin.castAdd H.edges.length x)
    change incidence H (tag _ _ (Fin.castAdd H.edges.length x)) (tag _ _ v) = true at hadj
    rw [left_tag] at hadj
    cases h : tag n H.edges.length v with
    | inl y => simp [h,incidence] at hadj
    | inr i =>
      refine ⟨i,List.mem_filterMap.mpr ⟨.inr i,List.mem_map.mpr ⟨v,hv,h⟩,rfl⟩,?_⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange _,by simpa [h,incidence] using hadj⟩
  have bound := Nat.add_le_add (hH.2 _ covers) (hD.2 _ coversDual)
  rw [parts_length] at bound
  simpa [tags] using bound

def HasTotalDominationNumber (G : SimpleGraph n) (a : Nat) : Prop :=
  (∃ T, T.Nodup ∧ IsTotalDominating G T ∧ T.length = a) ∧
  ∀ T, IsTotalDominating G T → a ≤ T.length

theorem z11_graph_degree : ∀ v, graphDegree (incidenceGraph z11) v = 5 := by decide +kernel
theorem z13_graph_degree : ∀ v, graphDegree (incidenceGraph z13) v = 6 := by decide +kernel

theorem z11_graph_total_domination : HasTotalDominationNumber (incidenceGraph z11) 8 := by
  refine ⟨⟨[0,1,2,3,11,12,13,14],by decide,?_,rfl⟩,
    fun _ => incidence_domination_lower z11_tau dual_z11_tau⟩
  unfold IsTotalDominating
  decide +kernel

theorem z13_graph_total_domination : HasTotalDominationNumber (incidenceGraph z13) 8 := by
  refine ⟨⟨[0,1,2,4,13,14,15,17],by decide,?_,rfl⟩,
    fun _ => incidence_domination_lower z13_tau dual_z13_tau⟩
  unfold IsTotalDominating
  decide +kernel

end HypergraphTransversal
