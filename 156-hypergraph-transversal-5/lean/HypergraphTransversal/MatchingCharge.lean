import HypergraphTransversal.Counting
import HypergraphTransversal.MatchingDefs

namespace HypergraphTransversal.Matching

variable {α : Type u} [DecidableEq α]

private def mark (x y : α) : Nat := if x = y then 1 else 0

private def occurrences (v : α) (p : α × α) : Nat := mark v p.1 + mark v p.2

private theorem mass_at_least (xs : List β) (f : β → Nat) (x : β) (hx : x ∈ xs) :
    f x ≤ mass xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · have := ih h
      simp only [mass_cons]
      omega

omit [DecidableEq α] in
private theorem mem_pair {M : List (α × α)} {v : α} (hv : v ∈ ends M) :
    ∃ p ∈ M, v = p.1 ∨ v = p.2 := by
  simpa [ends] using hv

private theorem occurs_pos {M : List (α × α)} {v : α} (hv : v ∈ ends M) :
    1 ≤ mass M (occurrences v) := by
  obtain ⟨p,hp,h⟩ := mem_pair hv
  have hh := mass_at_least M (occurrences v) p hp
  rcases h with rfl | rfl <;> simp [occurrences,mark] at hh <;> omega

private def unitCharge (M : List (α × α)) (e p : α × α) : Nat :=
  (if touch p.1 e then 1 else 0) + (if touch p.2 e then 1 else 0) +
  (if external M e && (touch p.1 e || touch p.2 e) then 1 else 0)

private theorem touch_cost {e : α × α} (h : e.1 ≠ e.2) (v : α) :
    (if touch v e then 1 else 0) = mark e.1 v + mark e.2 v := by
  by_cases h₁ : v = e.1 <;> by_cases h₂ : v = e.2 <;>
    simp only [touch,Bool.or_eq_true,beq_iff_eq,mark] <;> grind

private theorem extra_pos (M : List (α × α)) (e : α × α)
    (hx : external M e = true) (cover : e.1 ∈ ends M ∨ e.2 ∈ ends M) :
    1 ≤ mass M (fun p => if external M e && (touch p.1 e || touch p.2 e) then 1 else 0) := by
  obtain ⟨p,hp,ht⟩ : ∃ p ∈ M, touch p.1 e = true ∨ touch p.2 e = true := by
    rcases cover with h | h <;> obtain ⟨p,hp,hp'⟩ := mem_pair h <;>
      exact ⟨p,hp,by rcases hp' with h | h <;> simp [touch,← h]⟩
  apply Nat.le_trans _ (mass_at_least M _ p hp)
  rcases ht with ht | ht <;> simp [hx,ht]

private theorem edge_charge (M : List (α × α)) (e : α × α)
    (hl : e.1 ≠ e.2) (cover : e.1 ∈ ends M ∨ e.2 ∈ ends M) :
    2 ≤ mass M (unitCharge M e) := by
  have decomp : mass M (unitCharge M e) =
      mass M (occurrences e.1) + mass M (occurrences e.2) +
      mass M (fun p => if external M e && (touch p.1 e || touch p.2 e) then 1 else 0) := by
    rw [← mass_add, ← mass_add]
    apply mass_congr
    intro p _
    simp only [unitCharge, occurrences, touch_cost hl]
    omega
  rw [decomp]
  by_cases h₁ : e.1 ∈ ends M <;> by_cases h₂ : e.2 ∈ ends M
  · have := occurs_pos h₁
    have := occurs_pos h₂
    omega
  · have := occurs_pos h₁
    have := extra_pos M e (by simp [external,h₂]) cover
    omega
  · have := occurs_pos h₂
    have := extra_pos M e (by simp [external,h₁]) cover
    omega
  · exact (cover.elim h₁ h₂).elim

theorem charge_bound (E M : List (α × α)) (hl : ∀ e ∈ E, e.1 ≠ e.2)
    (_hm : MatchingIn E M) (hcover : ∀ e ∈ E, e.1 ∈ ends M ∨ e.2 ∈ ends M)
    (hd : ∀ v, E.countP (touch v) ≤ 5)
    (hext : ∀ p ∈ M, E.countP (fun e => external M e && (touch p.1 e || touch p.2 e)) ≤ 4) :
    E.length ≤ 7 * M.length := by
  have lower := mass_mono E (f := fun _ => 2) (fun e he => edge_charge M e (hl e he) (hcover e he))
  rw [mass_const, mass_swap] at lower
  have upper := mass_mono M (f := fun p => mass E (fun e => unitCharge M e p))
    (g := fun _ => 14) (by
      intro p hp
      simp only [unitCharge, mass_add, mass_indicator]
      have := hd p.1
      have := hd p.2
      have := hext p hp
      omega)
  rw [mass_const] at upper
  omega

end HypergraphTransversal.Matching
