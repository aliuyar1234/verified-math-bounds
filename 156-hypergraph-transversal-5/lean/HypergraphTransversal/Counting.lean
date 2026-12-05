import HypergraphTransversal.Defs

namespace HypergraphTransversal

def mass (xs : List α) (f : α → Nat) := (xs.map f).sum

@[simp] theorem mass_nil (f : α → Nat) : mass [] f = 0 := rfl
@[simp] theorem mass_cons (x : α) (xs : List α) (f : α → Nat) :
    mass (x :: xs) f = f x + mass xs f := rfl

theorem mass_mono {f g : α → Nat} (xs : List α) (h : ∀ x ∈ xs, f x ≤ g x) :
    mass xs f ≤ mass xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem mass_congr {f g : α → Nat} (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    mass xs f = mass xs g := Nat.le_antisymm (mass_mono _ fun x hx => Nat.le_of_eq (h x hx))
      (mass_mono _ fun x hx => Nat.le_of_eq (h x hx).symm)

theorem mass_add (xs : List α) (f g : α → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs <;> simp_all <;> omega

theorem mass_mul (xs : List α) (c : Nat) (f : α → Nat) :
    mass xs (fun x => c * f x) = c * mass xs f := by
  induction xs <;> simp_all [Nat.mul_add]

theorem mass_const (xs : List α) (c : Nat) : mass xs (fun _ => c) = c * xs.length := by
  induction xs <;> simp_all [Nat.mul_succ,Nat.add_comm]

theorem mass_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    mass xs (fun x => mass ys (f x)) = mass ys (fun y => mass xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [mass_const]
  | cons x xs ih => simp [mass_add, ih]

theorem mass_indicator (xs : List α) (f : α → Bool) :
    mass xs (fun x => if f x then 1 else 0) = xs.countP f := by
  induction xs <;> simp_all [List.countP_cons, Nat.add_comm]

theorem indicator_size {xs ys : List α} [DecidableEq α] (hx : xs.Nodup) (hy : ys.Nodup)
    (hsub : ys ⊆ xs) : mass xs (fun x => if x ∈ ys then 1 else 0) = ys.length := by
  rw [← show (fun x => if decide (x ∈ ys) = true then 1 else 0) =
      (fun x => if x ∈ ys then 1 else 0) by simp, mass_indicator, List.countP_eq_length_filter]
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset (hx.filter _)
    intro x h
    simpa using (List.mem_filter.mp h).2
  · apply hy.length_le_of_subset
    intro x h
    exact List.mem_filter.mpr ⟨hsub h, by simpa using h⟩

theorem degree_mass (H : Hypergraph n) (v : Fin n) :
    degree H v = mass H.edges (fun e => if v ∈ e then 1 else 0) := by
  simpa [degree] using (mass_indicator H.edges (fun e => decide (v ∈ e))).symm

theorem sum_degrees {H : Hypergraph n} (hu : Uniform H k) :
    mass (List.finRange n) (degree H) = k * H.edges.length := by
  rw [mass_congr _ (fun x _ => degree_mass H x)]
  rw [mass_swap, ← mass_const]
  apply mass_congr
  intro e he
  rw [indicator_size (List.nodup_finRange _) (H.nodup _ he) (fun {_} _ => List.mem_finRange _)]
  exact hu _ he

def residual (H : Hypergraph n) (S : List (Fin n)) : Hypergraph n :=
  ⟨H.edges.filter (fun e => !(S.any (fun v => v ∈ e))), fun e he => H.nodup e (List.mem_filter.mp he).1⟩

theorem residual_mem {H : Hypergraph n} {S e} :
    e ∈ (residual H S).edges ↔ e ∈ H.edges ∧ ∀ x ∈ S, x ∉ e := by
  simp [residual]

theorem residual_uniform {H : Hypergraph n} (hu : Uniform H k) (S) : Uniform (residual H S) k :=
  fun e he => hu e (residual_mem.mp he).1

theorem residual_degree_le (H : Hypergraph n) (S v) : degree (residual H S) v ≤ degree H v :=
  List.filter_sublist.countP_le

theorem residual_single_length (H : Hypergraph n) (v : Fin n) :
    (residual H [v]).edges.length + degree H v = H.edges.length := by
  have h := List.length_eq_countP_add_countP (fun e : List (Fin n) => decide (v ∈ e)) (l := H.edges)
  simpa [degree,residual,List.countP_eq_length_filter,Nat.add_comm] using h.symm

theorem insert_cover {H : Hypergraph n} (v : Fin n) {T : List (Fin n)}
    (ht : T.Nodup) (hc : IsTransversal (residual H [v]) T) :
    ∃ U, U.Nodup ∧ IsTransversal H U ∧ U.length ≤ T.length+1 := by
  by_cases hv : v ∈ T
  · refine ⟨T,ht,?_,by omega⟩
    intro e he
    by_cases h : v ∈ e
    · exact ⟨v,hv,h⟩
    · exact hc e (residual_mem.mpr ⟨he,by simpa using h⟩)
  · refine ⟨v :: T,List.nodup_cons.mpr ⟨hv,ht⟩,?_,by simp⟩
    intro e he
    by_cases h : v ∈ e
    · exact ⟨v,by simp,h⟩
    · obtain ⟨x,hx,he'⟩ := hc e (residual_mem.mpr ⟨he,by simpa using h⟩)
      exact ⟨x,by simp [hx],he'⟩

end HypergraphTransversal

