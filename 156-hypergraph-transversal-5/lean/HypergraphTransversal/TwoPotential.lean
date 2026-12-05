import HypergraphTransversal.Counting

namespace HypergraphTransversal.Two

def weight (d : Nat) := [0,7,9][d]?.getD 0

/-- At degrees at most two, seven times the incidence count splits into
    the cover budget and five units for every doubly incident vertex. -/
theorem potential_identity (H : Hypergraph n) (hu : Uniform H 5) (hd : MaxDegree H 2) :
    potential H weight + 5 * (List.finRange n).countP (fun v => degree H v == 2) =
      35 * H.edges.length := by
  let V := List.finRange n
  let twice (v : Fin n) : Nat := if degree H v == 2 then 1 else 0
  have hmass : mass V (fun v => weight (degree H v) + 5 * twice v) =
      mass V (fun v => 7 * degree H v) := by
    apply mass_congr
    intro v _
    have h := hd v
    unfold twice
    generalize degree H v = d at *
    have hm : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hm with he | he | he <;> subst d <;> decide
  rw [mass_add, mass_mul, mass_mul] at hmass
  change mass V (fun v => weight (degree H v)) + 5 * V.countP (fun v => degree H v == 2) =
    35 * H.edges.length
  have hit : mass V twice = V.countP (fun v => degree H v == 2) := mass_indicator _ _
  rw [hit, show mass V (degree H) = 5 * H.edges.length from sum_degrees hu] at hmass
  omega

/-- The nonempty edges have a smallest transversal on the original vertex set. -/
theorem exists_tau {H : Hypergraph n} (hu : Uniform H 5) : ∃ t, HasTau H t := by
  let V := List.finRange n
  have canon (T : List (Fin n)) (ht : IsTransversal H T) :
      ∃ U, U.Nodup ∧ IsTransversal H U ∧ U.length ≤ T.length := by
    let U := V.filter (fun v => v ∈ T)
    have hU : U.Nodup := (List.nodup_finRange n).filter _
    refine ⟨U,hU,?_,hU.length_le_of_subset ?_⟩
    · intro e he
      obtain ⟨v,hv,hev⟩ := ht e he
      exact ⟨v,List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using hv⟩,hev⟩
    · intro v hv
      simpa using (List.mem_filter.mp hv).2
  have minimal (b : Nat) (hb : ∃ T : List (Fin n), T.Nodup ∧ IsTransversal H T ∧ T.length = b) :
      ∃ t, HasTau H t := by
    induction b using Nat.strongRecOn with
    | ind b ih =>
      by_cases hmin : ∀ T, IsTransversal H T → b ≤ T.length
      · exact ⟨b,hb,hmin⟩
      · apply Classical.byContradiction
        intro hn
        apply hmin
        intro T hT
        by_cases hlt : T.length < b
        · obtain ⟨U,hu1,hu2,hu3⟩ := canon T hT
          exact False.elim (hn (ih U.length (by omega) ⟨U,hu1,hu2,rfl⟩))
        · omega
  apply minimal V.length
  refine ⟨V,List.nodup_finRange n,?_,rfl⟩
  intro e he
  have h := hu e he
  cases e with
  | nil => simp at h
  | cons v vs => exact ⟨v,List.mem_finRange _,by simp⟩

end HypergraphTransversal.Two
