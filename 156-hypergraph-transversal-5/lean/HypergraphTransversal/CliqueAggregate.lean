import HypergraphTransversal.CliqueData

namespace HypergraphTransversal.Clique

variable {α : Type}

theorem mass_at {g : α → Nat} {xs : List α} {x : α} (hx : x ∈ xs) :
    g x ≤ mass xs g := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · have h' := ih h
      rw [mass_cons]
      omega

private theorem sum_clipped (s : Nat) (xs : List α) (g : α → Nat) :
    mass xs (fun x => g x - s) ≤ mass xs g - s := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [mass_cons]; omega

variable [DecidableEq α]

theorem sum_trace_lengths (C : List α) (E : List (List α)) (hc : C.Nodup)
    (he : ∀ f ∈ E, f.Nodup ∧ f ⊆ C)
    (hd : ∀ u ∈ C, E.countP (fun e => decide (u ∈ e)) = D) :
    mass E List.length = D * C.length := by
  have id := mass_incidence C E (fun _ => 1) hc he
  rw [← mass_const C D]
  calc
    _ = mass C (fun u => mass E (fun f => if u ∈ f then 1 else 0)) := by simpa using id.symm
    _ = _ := by
      apply mass_congr
      intro u hu
      simpa using (mass_indicator E (fun f => decide (u ∈ f))).trans (hd u hu)

theorem sum_holes (C : List α) (E : List (List α)) (hc : C.Nodup)
    (he : ∀ f ∈ E, f.Nodup ∧ f ⊆ C) :
    mass C (holes k E) = mass E (fun f => f.length*(k-f.length)) :=
  mass_incidence C E _ hc he

theorem repeat_slot_identity (C : List α) (E : List (List α)) (hc : C.Nodup)
    (he : ∀ f ∈ E, f.Nodup ∧ f ⊆ C)
    (ident : ∀ u ∈ C, reps E C u + holes k E u = L) :
    mass C (reps E C) + mass E (fun f => f.length*(k-f.length)) = C.length*L := by
  rw [← sum_holes C E hc he, ← mass_add, mass_congr C ident, mass_const, Nat.mul_comm]

theorem minimum_trace_size (C : List α) (E : List (List α))
    (he : ∀ f ∈ E, f ⊆ C ∧ f ≠ [])
    (ident : ∀ u ∈ C, reps E C u + holes k E u = L)
    (hf : f ∈ E) : k - f.length ≤ L := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil f (he f hf).2
  have hi := ident u ((he f hf).1 hu)
  have ha := mass_at (g := fun e => if u ∈ e then k-e.length else 0) hf
  rw [show (if u ∈ f then k-f.length else 0) = k-f.length by simp [hu]] at ha
  change k - f.length ≤ holes k E u at ha
  omega

theorem repeat_penalty (C : List α) (E : List (List α)) (hc : C.Nodup)
    (he : ∀ f ∈ E, f.Nodup ∧ f ⊆ C)
    (ident : ∀ u ∈ C, reps E C u + holes k E u = L)
    (low : ∀ u ∈ C, reps E C u ≤ B) (hBL : B ≤ L) :
    mass C (reps E C) + mass E (fun f => f.length*((k-f.length)+B-L)) ≤ C.length*B := by
  let correction (f : List α) := (k-f.length)+B-L
  rw [← mass_incidence C E correction hc he, ← mass_add, Nat.mul_comm, ← mass_const]
  apply mass_mono
  intro u hu
  let g (f : List α) := if u ∈ f then k-f.length else 0
  have hs := sum_clipped (L-B) E g
  have eqn : (fun f => if u ∈ f then correction f else 0) = (fun f => g f - (L-B)) := by
    funext f
    dsimp [g,correction]
    split <;> omega
  rw [eqn]
  have hi := ident u hu
  have hl := low u hu
  change reps E C u + mass E g = L at hi
  omega

end HypergraphTransversal.Clique

