import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic

namespace DiffBases

def Covers (n : ℕ) (A : Finset ℤ) : Prop :=
  ∀ k : ℤ, 1 ≤ k → k ≤ n → ∃ a ∈ A, ∃ b ∈ A, a - b = k

theorem Covers.nonempty {n : ℕ} {A : Finset ℤ} (hc : Covers n A) (hn : 1 ≤ n) :
    A.Nonempty := by
  obtain ⟨a, ha, _⟩ := hc 1 le_rfl (by exact_mod_cast hn)
  exact ⟨a, ha⟩

theorem Covers.signed {n : ℕ} {A : Finset ℤ} (hc : Covers n A) (hn : 1 ≤ n)
    (k : ℤ) (hl : -(n : ℤ) ≤ k) (hu : k ≤ n) :
    ∃ p ∈ A ×ˢ A, p.1 - p.2 = k := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · obtain ⟨a, ha, b, hb, hab⟩ := hc (-k) (by omega) (by omega)
    exact ⟨(b,a), Finset.mem_product.mpr ⟨hb, ha⟩, by dsimp; omega⟩
  · obtain ⟨a, ha⟩ := hc.nonempty hn
    exact ⟨(a,a), Finset.mem_product.mpr ⟨ha, ha⟩, sub_self _⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := hc k (by omega) hu
    exact ⟨(a,b), Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩

theorem sum_over_represented {ι : Type*} (s : Finset ι) (A : Finset ℤ)
    (key : ι → ℤ) (hi : Set.InjOn key s)
    (hc : ∀ i ∈ s, ∃ p ∈ A ×ˢ A, p.1 - p.2 = key i)
    (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ∑ i ∈ s, w (key i) ≤ ∑ p ∈ A ×ˢ A, w (p.1 - p.2) := by
  classical
  let pick (i : ι) := if h : i ∈ s then (hc i h).choose else (0,0)
  have spec (i : ι) (h : i ∈ s) :
      pick i ∈ A ×ˢ A ∧ (pick i).1 - (pick i).2 = key i := by
    simpa [pick, h] using (hc i h).choose_spec
  apply Finset.sum_le_sum_of_injOn pick
  · intro i hi' j hj heq
    apply hi hi' hj
    rw [← (spec i hi').2, heq, (spec j hj).2]
  · intro p hp
    obtain ⟨i, his, rfl⟩ := Finset.mem_image.mp hp
    exact (spec i his).1
  · intro i his
    exact le_of_eq (congrArg w (spec i his).2.symm)
  · exact fun p _ _ ↦ hw _

end DiffBases
