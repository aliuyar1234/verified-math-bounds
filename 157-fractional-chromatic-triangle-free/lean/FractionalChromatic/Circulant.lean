import FractionalChromatic.Graph

private def circulantAdj (u v : Fin 13) : Bool :=
  let step (a b : Fin 13) := (a.val + 1) % 13 == b.val || (a.val + 5) % 13 == b.val
  step u v || step v u

def c13_1_5 : SimpleGraph 13 where
  adj := circulantAdj
  symm := by intro u v; apply Bool.or_comm
  loopless := by decide

theorem c13_triangle_free : TriangleFree c13_1_5 := by
  unfold TriangleFree
  decide +kernel

theorem c13_regular : ∀ v, degree c13_1_5 v = 4 := by decide +kernel

namespace FractionalChromatic

/-- Branch on whether the first available vertex belongs to the set. -/
def indepNumber (G : SimpleGraph n) (S : List (Fin n)) : Nat :=
  match S with
  | [] => 0
  | v :: tail =>
    max (indepNumber G tail) (1 + indepNumber G (tail.filter (fun u => !G.adj v u)))
termination_by S.length
decreasing_by
  · simp
  · rw [List.length_unattach]
    exact Nat.lt_of_le_of_lt (List.length_filter_le ..) (by simp)

theorem length_le_indepNumber (G : SimpleGraph n) (S I : List (Fin n))
    (hI : I.Nodup) (hi : IsIndep G I) (hS : I ⊆ S) : I.length ≤ indepNumber G S := by
  match S with
  | [] =>
    have : I = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by simpa using hS hx
    simp [this, indepNumber]
  | v :: tail =>
    rw [indepNumber]
    by_cases hv : v ∈ I
    · have hJ : ∀ u ∈ I.erase v, u ∈ I := fun _ h => List.mem_of_mem_erase h
      have hsub : I.erase v ⊆ tail.filter (fun u => !G.adj v u) := by
        intro u hu
        have hne : u ≠ v := fun e => hI.not_mem_erase (e ▸ hu)
        have ht := List.mem_cons.mp (hS (hJ _ hu))
        simp [ht.resolve_left hne, hi v hv u (hJ _ hu)]
      have bound := length_le_indepNumber G _ _ (hI.erase v)
        (fun u hu y hy => hi u (hJ _ hu) y (hJ _ hy)) hsub
      have len := List.length_erase_of_mem hv
      have pos := List.length_pos_of_mem hv
      omega
    · have hsub : I ⊆ tail := fun {u} hu =>
        (List.mem_cons.mp (hS hu)).resolve_left (fun e => hv (e ▸ hu))
      exact Nat.le_trans (length_le_indepNumber G tail I hI hi hsub) (Nat.le_max_left ..)
termination_by S.length
decreasing_by all_goals (first | (have := List.length_filter_le (fun u => !G.adj v u) tail; simp; omega) | simp)

end FractionalChromatic

theorem c13_indep_upper (I : List (Fin 13)) (hn : I.Nodup) (hi : IsIndep c13_1_5 I) :
    I.length ≤ 4 := by
  have cap : FractionalChromatic.indepNumber c13_1_5 (List.finRange 13) = 4 := by decide +kernel
  exact cap ▸ FractionalChromatic.length_le_indepNumber c13_1_5 _ I hn hi
    (fun {_} _ => List.mem_finRange _)

theorem c13_indep_four : ([0, 2, 4, 6] : List (Fin 13)).Nodup ∧
    IsIndep c13_1_5 [0, 2, 4, 6] ∧ ([0, 2, 4, 6] : List (Fin 13)).length = 4 := by
  unfold IsIndep
  decide +kernel

theorem c13_universal_lower (p q : Nat)
    (bound : ∀ {n : Nat} (G : SimpleGraph n), TriangleFree G →
      (∀ v, degree G v ≤ 4) → ∀ w : Fin n → Nat,
      ∃ I, I.Nodup ∧ IsIndep G I ∧ q * weightSum w (List.finRange n) ≤ p * weightSum w I) :
    13 * q ≤ 4 * p := by
  obtain ⟨I, hn, hi, h⟩ := bound c13_1_5 c13_triangle_free
    (fun v => Nat.le_of_eq (c13_regular v)) (fun _ => 1)
  simp only [weightSum_one, List.length_finRange] at h
  have h' := Nat.le_trans h (Nat.mul_le_mul_left p (c13_indep_upper I hn hi))
  simpa [Nat.mul_comm] using h'
