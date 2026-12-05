import HypergraphTransversal.Counting

namespace HypergraphTransversal

variable {α : Type} [DecidableEq α]

/-- Twice the sum over unordered pairs of their excess codegrees. -/
def sourcePairCost (E : List (List α)) (F : List α) :=
  mass F fun u => mass F fun v =>
    if u ≠ v then E.countP (fun e => decide (u ∈ e ∧ v ∈ e)) - 1 else 0

private def occurrence (e : List α) (u : α) : Nat := if u ∈ e then 1 else 0

private def pairOccurrence (e : List α) (u v : α) : Nat :=
  if u ≠ v ∧ u ∈ e ∧ v ∈ e then 1 else 0

private def meets (F e : List α) : Bool := F.any fun u => decide (u ∈ e)

private def pairMass (F e : List α) := mass F fun u => mass F (pairOccurrence e u)

private theorem local_pairs (e F : List α) (hn : F.Nodup) :
    2 * mass F (occurrence e) ≤ 2 * (if meets F e then 1 else 0) + pairMass F e := by
  induction F with
  | nil => simp [meets, pairMass]
  | cons u F ih =>
    obtain ⟨hu,hn⟩ := List.nodup_cons.mp hn
    specialize ih hn
    have hu' (v) (hv : v ∈ F) : u ≠ v := fun q => hu (q ▸ hv)
    have expand : pairMass (u :: F) e =
        (mass F (pairOccurrence e u) + mass F (fun v => pairOccurrence e v u)) + pairMass F e := by
      simp only [pairMass, mass_cons, mass_add]
      simp [pairOccurrence, Nat.add_assoc, Nat.add_left_comm]
    rw [expand, mass_cons]
    by_cases h : u ∈ e
    · have h₁ : mass F (pairOccurrence e u) = mass F (occurrence e) := by
        apply mass_congr
        intro v hv
        simp [pairOccurrence, occurrence, hu' v hv, h]
      have h₂ : mass F (fun v => pairOccurrence e v u) = mass F (occurrence e) := by
        apply mass_congr
        intro v hv
        simp [pairOccurrence, occurrence, Ne.symm (hu' v hv), h]
      simp [meets, occurrence, h, h₁, h₂] at *
      omega
    · simp [meets, occurrence, h] at *
      omega

private theorem count_occurrence (R : List (List α)) (u : α) :
    mass R (fun e => occurrence e u) = R.countP (fun e => decide (u ∈ e)) := by
  simpa [occurrence] using mass_indicator R (fun e => decide (u ∈ e))

private theorem cost_erase (E : List (List α)) (F : List α) (hF : F ∈ E) :
    sourcePairCost E F = mass (E.erase F) (pairMass F) := by
  let R := E.erase F
  have hc (u v) (hu : u ∈ F) (hv : v ∈ F) :
      (if u ≠ v then E.countP (fun e => decide (u ∈ e ∧ v ∈ e)) - 1 else 0) =
        mass R (fun e => pairOccurrence e u v) := by
    by_cases h : u = v
    · subst v
      simp [pairOccurrence, mass_const]
    · have hp := (List.perm_cons_erase hF).countP_eq (fun e => decide (u ∈ e ∧ v ∈ e))
      rw [hp]
      simp only [List.countP_cons, hu, hv, and_self, decide_true, ite_true, Nat.add_sub_cancel]
      simpa [pairOccurrence, h] using (mass_indicator R (fun e => decide (u ∈ e ∧ v ∈ e))).symm
  calc
    sourcePairCost E F =
        mass F (fun u => mass F (fun v => mass R (fun e => pairOccurrence e u v))) := by
      exact mass_congr F fun u hu => mass_congr F fun v hv => hc u v hu hv
    _ = mass F (fun u => mass R (fun e => mass F (fun v => pairOccurrence e u v))) := by
      exact mass_congr F fun u _ => mass_swap F R (fun v e => pairOccurrence e u v)
    _ = _ := mass_swap F R _

theorem source_hit_bound (E : List (List α)) (F : List α) {D p : Nat}
    (hF : F ∈ E) (hn : F.Nodup) (hpos : 0 < F.length)
    (hD : ∀ u ∈ F, E.countP (fun e => decide (u ∈ e)) = D)
    (hp : sourcePairCost E F ≤ 2*p) :
    max 1 (F.length*(D-1)+1-p) ≤ E.countP (fun e => F.any (fun u => decide (u ∈ e))) := by
  let R := E.erase F
  have degreeR (u) (hu : u ∈ F) :
      mass R (fun e => occurrence e u) = D-1 := by
    rw [count_occurrence]
    have eq := (List.perm_cons_erase hF).countP_eq (fun e => decide (u ∈ e))
    simp [hu,hD u hu] at eq
    change (E.erase F).countP _ = D-1
    omega
  have incidents :
      mass R (fun e => mass F (occurrence e)) = F.length*(D-1) := by
    rw [mass_swap]
    rw [mass_congr F degreeR, mass_const, Nat.mul_comm]
  have budget := mass_mono R (fun e _ => local_pairs e F hn)
  rw [mass_mul,incidents,mass_add,mass_mul,mass_indicator] at budget
  rw [cost_erase E F hF] at hp
  have self : meets F F = true := by
    cases F with
    | nil => simp at hpos
    | cons u t => simp [meets]
  have total := (List.perm_cons_erase hF).countP_eq (meets F)
  simp [self] at total
  change _ ≤ E.countP (meets F)
  change mass R (pairMass F) ≤ 2*p at hp
  change E.countP (meets F) = R.countP (meets F) + 1 at total
  omega

end HypergraphTransversal
