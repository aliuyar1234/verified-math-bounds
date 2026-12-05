import HypergraphTransversal.Counting

namespace HypergraphTransversal

def loss (H : Hypergraph n) (S : List (Fin n)) (v : Fin n) : Nat :=
  degree H v - degree (residual H S) v

def outsideLoss (H : Hypergraph n) (S : List (Fin n)) : Nat :=
  mass (List.finRange n) (fun v => if v ∈ S then 0 else loss H S v)

theorem residual_degree_zero_of_mem (H : Hypergraph n) (S : List (Fin n)) {v} (hv : v ∈ S) :
    degree (residual H S) v = 0 := by
  apply List.countP_eq_zero.mpr
  intro e he
  simpa using (residual_mem.mp he).2 v hv

theorem selected_degree_balance {H : Hypergraph n} {S : List (Fin n)} {k D : Nat}
    (hu : Uniform H k) (hS : S.Nodup) (hD : ∀ v ∈ S, degree H v = D) :
    outsideLoss H S + D*S.length + k*(residual H S).edges.length = k*H.edges.length := by
  let V := List.finRange n
  have hc : mass V (fun v => if v ∈ S then 1 else 0) = S.length :=
    indicator_size (List.nodup_finRange _) hS (fun {_} _ => List.mem_finRange _)
  rw [← sum_degrees hu, ← sum_degrees (residual_uniform hu S), outsideLoss, ← hc, ← mass_mul,
    ← mass_add, ← mass_add]
  apply mass_congr
  intro v _
  by_cases hv : v ∈ S
  · simp [hv, hD v hv, residual_degree_zero_of_mem H S hv]
  · have := residual_degree_le H S v
    simp [hv,loss]
    omega

theorem outsideLoss_eq {H : Hypergraph n} {S : List (Fin n)} {k D : Nat}
    (hu : Uniform H k) (hS : S.Nodup) (hD : ∀ v ∈ S, degree H v = D) :
    outsideLoss H S = k*(H.edges.length-(residual H S).edges.length)-D*S.length := by
  have := selected_degree_balance hu hS hD
  rw [Nat.mul_sub]
  omega

private theorem unique_intersection_mass {S e : List (Fin n)} (hS : S.Nodup)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x ∈ e → y ∈ e → x = y) :
    mass S (fun x => if x ∈ e then 1 else 0) = if S.any (fun x => x ∈ e) then 1 else 0 := by
  let p := fun x : Fin n => decide (x ∈ e)
  have hc := mass_indicator S p
  simp only [p,decide_eq_true_eq] at hc
  rw [hc,List.countP_eq_length_filter]
  by_cases h : S.any p = true
  · obtain ⟨x,hx,hxe⟩ := List.any_eq_true.mp h
    have hm : x ∈ S.filter p := List.mem_filter.mpr ⟨hx,hxe⟩
    have hlo := List.length_pos_of_mem hm
    have hhi : (S.filter p).length ≤ [x].length := by
      apply List.Nodup.length_le_of_subset (hS.filter _)
      intro y hy
      obtain ⟨hy,hye⟩ := List.mem_filter.mp hy
      simp only [List.mem_singleton]
      exact hu y hy x hx (of_decide_eq_true hye) (of_decide_eq_true hxe)
    change (S.filter p).length = if S.any p then 1 else 0
    simp only [h, ↓reduceIte]
    simp only [List.length_singleton] at hhi
    omega
  · have hz : S.filter p = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      exact h (List.any_eq_true.mpr ⟨x,(List.mem_filter.mp hx).1,(List.mem_filter.mp hx).2⟩)
    change (S.filter p).length = if S.any p then 1 else 0
    simp [hz,h]

theorem selected_edges_independent {H : Hypergraph n} {S : List (Fin n)} {D : Nat}
    (hS : S.Nodup) (hD : ∀ v ∈ S, degree H v = D)
    (hind : ∀ e ∈ H.edges, ∀ x ∈ S, ∀ y ∈ S, x ∈ e → y ∈ e → x = y) :
    D*S.length + (residual H S).edges.length = H.edges.length := by
  let p := fun e : List (Fin n) => S.any (fun v => v ∈ e)
  have h : D*S.length = H.edges.countP p := calc
    D*S.length = mass S (degree H) := by
      rw [← mass_const]
      exact mass_congr S (fun x hx => (hD x hx).symm)
    _ = mass S (fun x => mass H.edges (fun e => if x ∈ e then 1 else 0)) :=
      mass_congr _ fun x _ => degree_mass H x
    _ = mass H.edges (fun e => mass S (fun x => if x ∈ e then 1 else 0)) := mass_swap _ _ _
    _ = mass H.edges (fun e => if p e then 1 else 0) :=
      mass_congr _ fun e he => unique_intersection_mass hS (hind e he)
    _ = _ := mass_indicator _ _
  rw [h]
  have cond : (fun e => !(p e)) = (fun e => decide (¬p e = true)) := by
    funext e
    cases p e <;> decide
  change H.edges.countP p + (H.edges.filter (fun e => !(p e))).length = H.edges.length
  rw [cond, ← List.countP_eq_length_filter]
  exact (List.length_eq_countP_add_countP p).symm

theorem outsideLoss_independent {H : Hypergraph n} {S : List (Fin n)} {k D : Nat}
    (hu : Uniform H k) (hS : S.Nodup) (hD : ∀ v ∈ S, degree H v = D)
    (hind : ∀ e ∈ H.edges, ∀ x ∈ S, ∀ y ∈ S, x ∈ e → y ∈ e → x = y) :
    outsideLoss H S = D*(k-1)*S.length := by
  have hp := selected_edges_independent hS hD hind
  rw [outsideLoss_eq hu hS hD, show H.edges.length - (residual H S).edges.length = D*S.length by omega,
    Nat.mul_comm D (k-1), Nat.mul_assoc, Nat.sub_mul, Nat.one_mul]

theorem outsideLoss_singleton {H : Hypergraph n} {k} (hu : Uniform H k) (v : Fin n) :
    outsideLoss H [v] = degree H v * (k-1) := by
  have hd : ∀ x ∈ [v], degree H x = degree H v := by simp
  have hind : ∀ e ∈ H.edges, ∀ x ∈ [v], ∀ y ∈ [v], x ∈ e → y ∈ e → x = y := by simp
  simpa using outsideLoss_independent hu (S := [v]) (by simp) hd hind

end HypergraphTransversal
