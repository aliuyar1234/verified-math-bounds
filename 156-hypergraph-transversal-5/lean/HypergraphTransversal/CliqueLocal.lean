import HypergraphTransversal.CliqueData
import HypergraphTransversal.LiftData

namespace HypergraphTransversal.Clique

private theorem mass_erase [DecidableEq α] (l : List α) (x : α) (hx : x ∈ l)
    (f : α → Nat) : mass l f = f x + mass (l.erase x) f := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      simp
    · have hxy : x ≠ y := Ne.symm h
      have hy := ih ((List.mem_cons.mp hx).resolve_left hxy)
      simp [h]
      omega

theorem mass_subset [DecidableEq α] (S V : List α) (hs : S.Nodup) (hsub : S ⊆ V)
    (f : α → Nat) : mass S f ≤ mass V f := by
  induction S generalizing V with
  | nil => simp
  | cons x S ih =>
    have hx := hsub (List.mem_cons_self ..)
    rw [mass_erase V x hx]
    apply Nat.add_le_add_left
    apply ih (V.erase x) (List.nodup_cons.mp hs).2
    intro u hu
    have hne : u ≠ x := fun h => (List.nodup_cons.mp hs).1 (h ▸ hu)
    exact (List.mem_erase_of_ne hne).mpr (hsub (List.mem_cons_of_mem _ hu))

theorem mass_event (l : List α) (p : α → Bool) (a : Nat) :
    mass l (fun x => if p x then a else 0) = l.countP p * a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, Nat.add_mul, Nat.add_comm]

/-- Count the slots on incident edges other than the chosen vertex itself.
    Each slot is either internal or is absent from the trace. -/
private theorem internal_slots [DecidableEq α] (E : List (List α)) (V : List α)
    (u : α) (k : Nat) (hv : V.Nodup) (hu : u ∈ V)
    (hE : ∀ e ∈ E, e.Nodup ∧ e ⊆ V ∧ e.length ≤ k) :
    mass (V.erase u) (fun v => E.countP (fun e => decide (u ∈ e ∧ v ∈ e))) +
        mass E (fun e => if u ∈ e then k-e.length else 0) =
      E.countP (fun e => decide (u ∈ e)) * (k-1) := by
  let slot (v : α) (e : List α) := if u ∈ e ∧ v ∈ e then 1 else 0
  have hc : ∀ v, E.countP (fun e => decide (u ∈ e ∧ v ∈ e)) = mass E (slot v) := by
    intro v
    simpa [slot] using (mass_indicator E (fun e => decide (u ∈ e ∧ v ∈ e))).symm
  rw [mass_congr _ (fun x _ => hc x), mass_swap, ←mass_add, ←mass_event]
  apply mass_congr
  intro e he
  obtain ⟨hne,hsub,hk⟩ := hE e he
  by_cases h : u ∈ e
  · have total := indicator_size hv hne hsub
    rw [mass_erase V u hu] at total
    simp [h] at total
    simp [slot,h]
    omega
  · simp [slot,h,mass_const]

private theorem excess_count [DecidableEq α] (V : List α) (u : α) (hu : u ∈ V)
    (hv : V.Nodup) (z : α → Nat) :
    mass (V.erase u) z = mass V (fun v => if u ≠ v then z v - 1 else 0) +
      mass V (fun v => if u ≠ v ∧ 0 < z v then 1 else 0) := by
  rw [mass_erase V u hu (fun v => if u ≠ v then z v - 1 else 0),
    mass_erase V u hu (fun v => if u ≠ v ∧ 0 < z v then 1 else 0)]
  simp only [ne_self_iff_false, ite_false, false_and, Nat.zero_add]
  rw [←mass_add]
  apply mass_congr
  intro v hm
  have hne : u ≠ v := by
    intro he
    subst v
    exact (List.nodup_cons.mp ((List.perm_cons_erase hu).nodup hv)).1 hm
  by_cases hp : 0 < z v <;> simp [hne,hp] <;> omega

private theorem clique_neighbors [DecidableEq α] (V : List α) (u : α) (hu : u ∈ V)
    (hv : V.Nodup) (z : α → Nat) (hz : ∀ v ∈ V, u ≠ v → 0 < z v) :
    mass V (fun v => if u ≠ v ∧ 0 < z v then 1 else 0) + 1 = V.length := by
  rw [mass_erase V u hu]
  simp only [ne_self_iff_false, false_and, ite_false, Nat.zero_add]
  have hpos : 0 < V.length := by cases V <;> simp_all
  rw [mass_congr (V.erase u) (g := fun _ => 1) (by
    intro x hx
    have hne : u ≠ x := by
      intro he
      subst x
      exact (List.nodup_cons.mp ((List.perm_cons_erase hu).nodup hv)).1 hx
    simp [hne,hz _ (List.mem_of_mem_erase hx) hne]),mass_const,
    List.length_erase_of_mem hu,Nat.one_mul]
  omega

theorem local_identity {H : Hypergraph n} {C : List (Fin n)} {u : Fin n} {k D : Nat}
    (hu : Uniform H k) (hc : C.Nodup) (hum : u ∈ C) (hd : degree H u = D)
    (clique : ∀ v ∈ C, u ≠ v → 0 < codeg H.edges u v) :
    reps (traces H C) C u + holes k (traces H C) u + C.length = D*(k-1)+1 := by
  let E := traces H C
  have he : ∀ e ∈ E, e.Nodup ∧ e ⊆ C ∧ e.length ≤ k := by
    intro e hm
    have := trace_properties hc hm
    exact ⟨this.1,this.2.1,trace_size_le hu hc hm⟩
  have hs := internal_slots E C u k hc hum he
  change mass (C.erase u) (codeg E u) + holes k E u = _ at hs
  rw [degree_traces hum,hd] at hs
  have hz : ∀ v ∈ C, u ≠ v → 0 < codeg E u v := by
    intro v hv hne
    rw [show codeg E u v = codeg H.edges u v from codeg_traces hum hv]
    exact clique _ hv hne
  have hn := clique_neighbors C u hum hc (codeg E u) hz
  have hrep := excess_count C u hum hc (codeg E u)
  change mass (C.erase u) (codeg E u) = reps E C u + _ at hrep
  change reps E C u + holes k E u + C.length = _
  omega

theorem local_reps_le_codeg {H : Hypergraph n} {C : List (Fin n)} {u : Fin n}
    (hc : C.Nodup) (hum : u ∈ C) :
    reps (traces H C) C u ≤ mass (List.finRange n) (pairExcess H.edges u) := by
  unfold reps
  rw [mass_congr C (g := pairExcess H.edges u) (by
    intro v hv
    simp [pairExcess,codeg_traces hum hv])]
  exact mass_subset _ _ hc (fun {_} _ => List.mem_finRange _) _

theorem local_reps_le_repeats {H : Hypergraph n} {C : List (Fin n)} {u : Fin n} {k D}
    (hu : Uniform H k) (hc : C.Nodup) (hum : u ∈ C) (hd : degree H u = D) :
    reps (traces H C) C u ≤ repeats H k D u := by
  apply Nat.le_trans (local_reps_le_codeg hc hum)
  let V := List.finRange n
  have hV : V.Nodup := List.nodup_finRange _
  have hm : u ∈ V := List.mem_finRange _
  have hE : ∀ e ∈ H.edges, e.Nodup ∧ e ⊆ V ∧ e.length ≤ k := by
    intro e he
    exact ⟨H.nodup e he,fun {_} _ => List.mem_finRange _,Nat.le_of_eq (hu e he)⟩
  have hs := internal_slots H.edges V u k hV hm hE
  have hz : mass H.edges (fun e => if u ∈ e then k-e.length else 0) = 0 := by
    rw [mass_congr H.edges (g := fun _ => 0) (by intro e he; simp [hu e he]),mass_const]
    simp
  rw [hz,Nat.add_zero] at hs
  change mass (V.erase u) (codeg H.edges u) = degree H u * _ at hs
  rw [hd] at hs
  have hrep := excess_count V u hm hV (codeg H.edges u)
  have hn : mass V (fun v => if u ≠ v ∧ 0 < codeg H.edges u v then 1 else 0) =
      neighborCount H u := by
    unfold neighborCount
    rw [←List.countP_eq_length_filter,←mass_indicator]
    apply mass_congr
    intro v _
    simp [codeg]
  rw [hn] at hrep
  change mass V (pairExcess H.edges u) ≤ D*(k-1)-neighborCount H u
  change mass (V.erase u) (codeg H.edges u) =
    mass V (pairExcess H.edges u) + neighborCount H u at hrep
  omega

end HypergraphTransversal.Clique
