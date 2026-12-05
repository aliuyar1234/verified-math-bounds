import HypergraphTransversal.LiftData

namespace HypergraphTransversal

/-- Deleting all edges meeting C is permitted when P meets those same edges. -/
def CoversIncident (H : Hypergraph n) (C P : List (Fin n)) : Prop :=
  ∀ e ∈ H.edges, (∃ x ∈ C, x ∈ e) → ∃ y ∈ P, y ∈ e

theorem residual_strict {H : Hypergraph n} {S : List (Fin n)} {x : Fin n}
    (hx : x ∈ S) (hpos : 0 < degree H x) :
    (residual H S).edges.length < H.edges.length := by
  obtain ⟨e,he,hxe⟩ := List.countP_pos_iff.mp hpos
  apply List.length_filter_lt_length_iff_exists.mpr
  refine ⟨e,he,?_⟩
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true]
  exact ⟨x,hx,hxe⟩

theorem join_residual_cover {H : Hypergraph n} {C P T : List (Fin n)}
    (cover : CoversIncident H C P) (rest : IsTransversal (residual H C) T) :
    ∃ U, U.Nodup ∧ IsTransversal H U ∧ U.length ≤ P.length + T.length := by
  let U := (List.finRange n).filter (fun x => decide (x ∈ P ++ T))
  have memU (x : Fin n) : x ∈ U ↔ x ∈ P ++ T := by simp [U,List.mem_finRange]
  have nodup : U.Nodup := (List.nodup_finRange n).filter _
  refine ⟨U,nodup,?_,?_⟩
  · intro e he
    by_cases hit : ∃ x ∈ C, x ∈ e
    · obtain ⟨x,hx,hxe⟩ := cover e he hit
      exact ⟨x,(memU x).mpr (List.mem_append_left _ hx),hxe⟩
    · have hres : e ∈ (residual H C).edges :=
        residual_mem.mpr ⟨he, fun x hx hxe => hit ⟨x,hx,hxe⟩⟩
      obtain ⟨x,hx,hxe⟩ := rest e hres
      exact ⟨x,(memU x).mpr (List.mem_append_right _ hx),hxe⟩
  · simpa using nodup.length_le_of_subset (show U ⊆ P ++ T from fun {x} hx => (memU x).mp hx)

def PaidMove (H : Hypergraph n) (q : Nat) (w : Nat → Nat) : Prop :=
  ∃ C P, (residual H C).edges.length < H.edges.length ∧ CoversIncident H C P ∧
    q * P.length + potential (residual H C) w ≤ potential H w

/-- Strong induction on the number of indexed edges, retaining all vertices. -/
theorem lift_from_moves {k D q : Nat} {w : Nat → Nat}
    (base : DegreeBound k (D-1) q w)
    (step : ∀ {n} (H : Hypergraph n), Uniform H k → MaxDegree H D →
      (∃ x, degree H x = D) → PaidMove H q w) : DegreeBound k D q w := by
  intro n H
  generalize he : H.edges.length = m
  induction m using Nat.strongRecOn generalizing H with
  | ind m ih =>
    intro hu hd
    by_cases lo : MaxDegree H (D-1)
    · exact base H hu lo
    · have ex : ∃ x, degree H x = D := by
        apply Classical.byContradiction
        intro no
        apply lo
        intro x
        have hn : degree H x ≠ D := fun hh => no ⟨x,hh⟩
        have := hd x
        omega
      obtain ⟨C,P,less,hp,paid⟩ := step H hu hd ex
      obtain ⟨T,_,ht,bound⟩ := ih _ (by omega) _ rfl (residual_uniform hu C)
        (fun v => Nat.le_trans (residual_degree_le H C v) (hd v))
      obtain ⟨U,hn,hc,hsize⟩ := join_residual_cover hp ht
      refine ⟨U,hn,hc,?_⟩
      have h := Nat.mul_le_mul_left q hsize
      rw [Nat.mul_add] at h
      omega

end HypergraphTransversal
