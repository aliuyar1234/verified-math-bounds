import Init

namespace Domination

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

def degree (G : SimpleGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (G.adj v)).length

def IsDominating (G : SimpleGraph n) (D : List (Fin n)) : Prop :=
  ∀ v : Fin n, v ∈ D ∨ ∃ u ∈ D, G.adj u v = true

def covers (G : SimpleGraph n) (D : List (Fin n)) (v : Fin n) : Bool :=
  D.any fun u => u == v || G.adj u v

def white (G : SimpleGraph n) (D : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun v => !(covers G D v)

def whiteDegree (G : SimpleGraph n) (W : List (Fin n)) (v : Fin n) : Nat :=
  (W.filter (G.adj v)).length

structure Params where
  d : Nat
  T : Nat
  w : Nat
  b : Nat → Nat

def weight (P : Params) (G : SimpleGraph n) (W : List (Fin n)) (v : Fin n) : Nat :=
  if v ∈ W then P.w else P.b (whiteDegree G W v)

def mass (P : Params) (G : SimpleGraph n) (W : List (Fin n)) : Nat :=
  ((List.finRange n).map (weight P G W)).sum

def potential (P : Params) (G : SimpleGraph n) (D : List (Fin n)) : Nat :=
  mass P G (white G D)

theorem covers_iff (G : SimpleGraph n) (D : List (Fin n)) (v : Fin n) :
    covers G D v = true ↔ v ∈ D ∨ ∃ u ∈ D, G.adj u v = true := by
  simp only [covers, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨u, hu, rfl | ha⟩
    · exact Or.inl hu
    · exact Or.inr ⟨u, hu, ha⟩
  · rintro (hv | ⟨u, hu, ha⟩)
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr ha⟩

@[simp] theorem mem_white (G : SimpleGraph n) (D : List (Fin n)) (v : Fin n) :
    v ∈ white G D ↔ covers G D v = false := by simp [white]

@[simp] theorem white_nil (G : SimpleGraph n) : white G [] = List.finRange n := by
  simp [white, covers]

theorem white_empty_iff (G : SimpleGraph n) (D : List (Fin n)) :
    white G D = [] ↔ IsDominating G D := by
  simp only [List.eq_nil_iff_forall_not_mem, mem_white, Bool.not_eq_false, IsDominating,
    covers_iff]

theorem potential_nil (P : Params) (G : SimpleGraph n) :
    potential P G [] = n * P.w := by
  have eqw : weight P G (List.finRange n) = fun _ => P.w := by
    funext v
    simp [weight]
  have hc (l : List (Fin n)) : (l.map fun _ => P.w).sum = l.length * P.w := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  simp [potential, mass, eqw, hc]

/-- Every step appends fresh vertices and pays for their number with lost potential. -/
def GoodMove (P : Params) (G : SimpleGraph n) (D A : List (Fin n)) : Prop :=
  A ≠ [] ∧ (A ++ D).Nodup ∧ potential P G (A ++ D) + P.T * A.length ≤ potential P G D

theorem finish_of_good_moves (P : Params) (G : SimpleGraph n) (hT : 0 < P.T)
    (step : ∀ D, D.Nodup → white G D ≠ [] → ∃ A, GoodMove P G D A) :
    ∃ D : List (Fin n), D.Nodup ∧ IsDominating G D ∧ P.T * D.length ≤ P.w * n := by
  suffices advance : ∀ D : List (Fin n), D.Nodup →
      ∃ E : List (Fin n), E.Nodup ∧ IsDominating G E ∧
        P.T * E.length ≤ P.T * D.length + potential P G D by
    simpa [potential_nil, Nat.mul_comm n P.w] using advance [] (by simp)
  intro D hD
  induction h : potential P G D using Nat.strongRecOn generalizing D with
  | ind z ih =>
    by_cases hw : white G D = []
    · exact ⟨D, hD, (white_empty_iff G D).mp hw, by omega⟩
    · obtain ⟨A, hA, hAD, hdrop⟩ := step D hD hw
      have hlen : 0 < A.length := List.length_pos_iff.mpr hA
      have hcost : 0 < P.T * A.length := Nat.mul_pos hT hlen
      obtain ⟨E, hE, hdom, hbound⟩ :=
        ih (potential P G (A ++ D)) (by omega) (A ++ D) hAD rfl
      refine ⟨E, hE, hdom, ?_⟩
      simp only [List.length_append, Nat.mul_add] at hbound
      omega

end Domination
