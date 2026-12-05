import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Forward and backward greedy walks stay inside the unit interval. Reflection and time reversal turn the forward construction into the backward construction. -/

namespace RingLoading

abbrev Seq := ℕ → ℝ

def move (u v : ℝ) (b : Bool) : ℝ := if b then v else -u

structure Walk (m : ℕ) (u v : Seq) where
  p : Seq
  bit : ℕ → Bool
  strip : ∀ k ≤ m, 0 ≤ p k ∧ p k ≤ 1
  step : ∀ i < m, p (i+1) = p i + move (u i) (v i) (bit i)

def Forward {m u v} (P : Walk m u v) : Prop :=
  ∀ i < m, if P.bit i then 2 * P.p (i+1) ≤ 1 + (u i + v i)
    else 1 - (u i + v i) ≤ 2 * P.p (i+1)

def Backward {m u v} (P : Walk m u v) : Prop :=
  ∀ i < m, if P.bit i then 1 - (u i + v i) ≤ 2 * P.p i
    else 2 * P.p i ≤ 1 + (u i + v i)

def Sizes (m : ℕ) (u v : Seq) : Prop :=
  ∀ i < m, 0 ≤ u i ∧ 0 ≤ v i ∧ u i + v i ≤ 1

noncomputable def pick (x u v : ℝ) : Bool := decide (2*x+v-u ≤ 1)

private theorem picked {x u v : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    (hd : 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1) :
    let b := pick x u v
    let y := x + move u v b
    (0 ≤ y ∧ y ≤ 1) ∧ (if b then 2*y ≤ 1+(u+v) else 1-(u+v) ≤ 2*y) := by
  dsimp only
  unfold pick move
  split_ifs <;> simp_all <;> constructor <;> (try constructor) <;> linarith

noncomputable def heights (u v : Seq) (a : ℝ) : Seq
  | 0 => a
  | n+1 => heights u v a n + move (u n) (v n) (pick (heights u v a n) (u n) (v n))

theorem forward_exists {m u v} (hd : Sizes m u v) {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) :
    ∃ P : Walk m u v, Forward P ∧ P.p 0 = a := by
  let p := heights u v a
  have hp : ∀ k ≤ m, 0 ≤ p k ∧ p k ≤ 1 := by
    intro k
    induction k with
    | zero => exact fun _ => ha
    | succ k ih =>
      intro hk
      exact (picked (ih (by omega)) (hd k (by omega))).1
  exact ⟨⟨p, fun i => pick (p i) (u i) (v i), hp, fun _ _ => rfl⟩,
    fun i hi => (picked (hp i (by omega)) (hd i hi)).2, rfl⟩

theorem backward_exists {m u v} (hd : Sizes m u v) {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) :
    ∃ P : Walk m u v, Backward P ∧ P.p m = a := by
  let r := fun i => m - (i+1)
  have hr (i : ℕ) (hi : i < m) : r i < m := by dsimp [r]; omega
  obtain ⟨W, hW, h0⟩ := forward_exists
    (u := fun i => u (r i)) (v := fun i => v (r i))
    (fun i hi => hd _ (hr i hi)) (a := 1-a) (by constructor <;> linarith)
  have hidx (i : ℕ) (hi : i < m) : r (r i) = i ∧ m-i = r i+1 := by
    dsimp [r]; omega
  let P : Walk m u v := {
    p := fun i => 1 - W.p (m-i)
    bit := fun i => W.bit (r i)
    strip := by
      intro i hi
      have := W.strip (m-i) (by omega)
      constructor <;> linarith
    step := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := hidx i hi
      have hs := W.step _ (hr i hi)
      rw [h₁] at hs
      rw [h₂]
      change 1 - W.p (r i) = _
      linarith }
  refine ⟨P, ?_, ?_⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := hidx i hi
    have H := hW _ (hr i hi)
    dsimp only at H
    rw [h₁] at H
    dsimp [P]
    rw [h₂]
    split <;> rename_i hh <;> simp [hh] at H <;> linarith
  · dsimp [P]; simp [h0]

end RingLoading
