import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace Hadwiger

abbrev Point := Fin 4 → ℝ

/-- At least two distinct coordinates of the unit cube point are endpoints. -/
def Skeleton (x : Point) : Prop :=
  (∀ k, 0 ≤ x k ∧ x k ≤ 1) ∧ ∃ i j : Fin 4, i < j ∧
    (x i = 0 ∨ x i = 1) ∧ (x j = 0 ∨ x j = 1)

structure GridBox where
  lo : Fin 4 → ℤ
  hi : Fin 4 → ℤ

def GridBox.Contains (B : GridBox) (D : ℤ) (x : Point) : Prop :=
  ∀ k, (B.lo k : ℝ) ≤ D * x k ∧ D * x k ≤ (B.hi k : ℝ)

def GridBox.width (B : GridBox) : ℤ := ∑ k, (B.hi k - B.lo k)

def GridBox.below (B C : GridBox) : Bool :=
  decide (∀ k, C.lo k ≤ B.lo k ∧ B.hi k ≤ C.hi k)

theorem GridBox.mono {B C : GridBox} {D : ℤ} {x : Point}
    (h : B.below C = true) (hx : B.Contains D x) : C.Contains D x := by
  have hc : ∀ k, C.lo k ≤ B.lo k ∧ B.hi k ≤ C.hi k := of_decide_eq_true h
  intro k
  exact ⟨le_trans (by exact_mod_cast (hc k).1) (hx k).1,
    le_trans (hx k).2 (by exact_mod_cast (hc k).2)⟩

/-- Closed regions on both sides of each cut include the cutting plane. -/
inductive Partition (n : ℕ) where
  | leaf (box : Fin n)
  | split (axis : Fin 4) (cut : ℤ) (left right : Partition n)

def Partition.check {n} (boxes : Fin n → GridBox) (region : GridBox) : Partition n → Bool
  | .leaf i => region.below (boxes i)
  | .split a t l r =>
    l.check boxes {region with hi := Function.update region.hi a t} &&
    r.check boxes {region with lo := Function.update region.lo a t}

theorem Partition.sound {n} (boxes : Fin n → GridBox) (tree : Partition n) (B : GridBox)
    {D : ℤ} {x : Point} (h : tree.check boxes B = true) (hx : B.Contains D x) :
    ∃ i, (boxes i).Contains D x := by
  induction tree generalizing B with
  | leaf i => exact ⟨i, GridBox.mono h hx⟩
  | split a t l r hl hr =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases hxt : (D : ℝ) * x a ≤ (t : ℝ)
    · apply hl _ h₁
      intro k
      by_cases hk : k = a
      · subst k
        exact ⟨(hx a).1, by simpa using hxt⟩
      · simpa [Function.update_of_ne hk] using hx k
    · apply hr _ h₂
      intro k
      by_cases hk : k = a
      · subst k
        exact ⟨by simpa using (le_of_not_ge hxt), (hx a).2⟩
      · simpa [Function.update_of_ne hk] using hx k

def face (D : ℤ) (i j : Fin 4) (a b : Bool) : GridBox :=
  let fixed (k : Fin 4) (v : ℤ) :=
    if k = i then (if a then D else 0) else if k = j then (if b then D else 0) else v
  ⟨fun k => fixed k 0, fun k => fixed k D⟩

theorem Skeleton.cover {n : ℕ} (D : ℤ) (hD : 0 ≤ D) (boxes : Fin n → GridBox)
    (trees : Fin 4 → Fin 4 → Bool → Bool → Partition n)
    (verified : ∀ i j a b, i < j → (trees i j a b).check boxes (face D i j a b) = true)
    {x : Point} (hx : Skeleton x) : ∃ k, (boxes k).Contains D x := by
  obtain ⟨hc, i, j, hij, hi, hj⟩ := hx
  obtain ⟨a, ha⟩ : ∃ a : Bool, x i = if a then 1 else 0 := by
    rcases hi with h | h
    exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, x j = if b then 1 else 0 := by
    rcases hj with h | h
    exact ⟨false,h⟩
    exact ⟨true,h⟩
  apply (trees i j a b).sound boxes _ (verified i j a b hij)
  intro k
  have hD' : (0 : ℝ) ≤ D := by exact_mod_cast hD
  by_cases hk : k = i
  · subst k
    cases a <;> simp [face, ha]
  · by_cases hkj : k = j
    · subst k
      cases b <;> simp [face, hk, hb]
    · simp [face, hk, hkj]
      exact ⟨mul_nonneg hD' (hc k).1, by simpa using mul_le_mul_of_nonneg_left (hc k).2 hD'⟩

end Hadwiger
