import HypergraphTransversal.Profiles

namespace HypergraphTransversal.Profiles

/-- Adding one size to a prefix adds at most one available vertex's worth of incidences. -/
theorem capped_prefix_step (sizes : List Nat) (u i : Nat) :
    (((sizes.take (i+1)).map (fun s => min s (u+1))).sum) ≤
    (((sizes.take i).map (fun s => min s (u+1))).sum) + (u+1) := by
  rw [List.take_add_one, List.map_append, List.sum_append_nat]
  apply Nat.add_le_add_left
  cases sizes[i]? with
  | none => simp
  | some s => simpa using Nat.min_le_right s (u+1)

/-- The ceiling of the average rises by at most one when the prefix grows by one. -/
theorem greedy_remaining_mono (sizes : List Nat) (u : Nat) {a b : Nat} (hab : a ≤ b) :
    a - ((((sizes.take a).map (fun s => min s (u+1))).sum + u)/(u+1)) ≤
    b - ((((sizes.take b).map (fun s => min s (u+1))).sum + u)/(u+1)) := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step h ih =>
    apply Nat.le_trans ih
    rename_i c
    let need (i : Nat) := ((sizes.take i).map (fun s => min s (u+1))).sum
    have hs : need (c+1) ≤ need c + (u+1) := capped_prefix_step sizes u c
    have hd := Nat.div_le_div_right (c := u+1)
      (show need (c+1) + u ≤ need c + u + (u+1) by omega)
    rw [Nat.add_div_right _ (Nat.zero_lt_succ u)] at hd
    change c - ((need c + u)/(u+1)) ≤ c+1 - ((need (c+1)+u)/(u+1))
    simpa only [Nat.add_sub_add_right] using Nat.sub_le_sub_left hd (c+1)

private theorem cap_sum_bounds (xs : List Nat) (u : Nat) (hpos : ∀ s ∈ xs, 0 < s) :
    xs.length ≤ (xs.map (fun s => min s (u+1))).sum ∧
    (xs.map (fun s => min s (u+1))).sum ≤ xs.length * (u+1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hl,hu⟩ := ih (fun s hs => hpos s (List.mem_cons_of_mem _ hs))
    have hx := hpos x (by simp)
    have hmin := Nat.min_le_right x (u+1)
    have hlow : 1 ≤ min x (u+1) := Nat.le_min.mpr ⟨hx,by omega⟩
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    omega

/-- Each paid choice hits at least one trace, and at most the current trace budget. -/
theorem greedy_hit_bounds (sizes : List Nat) (u b : Nat) (hb : 0 < b)
    (hlen : b ≤ sizes.length) (hpos : ∀ s ∈ sizes, 0 < s) :
    1 ≤ ((((sizes.take b).map (fun s => min s (u+1))).sum + u)/(u+1)) ∧
    ((((sizes.take b).map (fun s => min s (u+1))).sum + u)/(u+1)) ≤ b := by
  obtain ⟨hl,hu⟩ := cap_sum_bounds (sizes.take b) u
    (fun s hs => hpos s (List.mem_of_mem_take hs))
  rw [List.length_take,Nat.min_eq_left hlen] at hl hu
  constructor
  · apply Nat.div_pos _ (Nat.zero_lt_succ u)
    omega
  · apply (Nat.div_le_iff_le_mul_add_pred (Nat.zero_lt_succ u)).2
    simpa only [Nat.succ_sub_one, Nat.mul_comm] using Nat.add_le_add_right hu u

/-- With one vertex left every term of a positive prefix contributes exactly one. -/
theorem greedy_last_hit (sizes : List Nat) (b : Nat) (hlen : b ≤ sizes.length)
    (hpos : ∀ s ∈ sizes, 0 < s) :
    (((sizes.take b).map (fun s => min s 1)).sum + 0)/1 = b := by
  obtain ⟨hl,hu⟩ := cap_sum_bounds (sizes.take b) 0
    (fun s hs => hpos s (List.mem_of_mem_take hs))
  simp only [List.length_take,Nat.min_eq_left hlen,Nat.zero_add,Nat.mul_one] at hl hu
  simpa using Nat.le_antisymm hu hl

/-- At every recursive call the budget fits the original prefix. On exhausting
    the vertices, the last choice has already reduced the budget to zero. -/
theorem greedy_le_vertices (sizes : List Nat) (hpos : ∀ s ∈ sizes, 0 < s)
    (u b : Nat) (hlen : b ≤ sizes.length) (hempty : u = 0 → b = 0) :
    greedy sizes u b ≤ u := by
  induction u generalizing b with
  | zero => simp [greedy,hempty rfl]
  | succ u ih =>
    by_cases hz : b = 0
    · simp [greedy,hz]
    · simp only [greedy, hz, ↓reduceIte]
      apply Nat.le_trans (Nat.add_le_add_left _ 1) (Nat.le_of_eq (Nat.add_comm 1 u))
      apply ih
      · exact Nat.le_trans (Nat.sub_le _ _) hlen
      · rintro rfl
        rw [greedy_last_hit sizes b hlen hpos,Nat.sub_self]

end HypergraphTransversal.Profiles
