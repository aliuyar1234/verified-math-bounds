module

public import HerzogSchonheim.Density
import Mathlib.Tactic.Linarith

/-! # A single prime-index step of the union comparison

B consists of events present in every fiber. For each new hit y, dividing
by q gives a local hit in some fiber. All q lifts of y/q modulo M/q yield
local hits outside B. The injection works with repeated local indices.
-/

public section
namespace HerzogSchonheim

open Finset

theorem merge_step {X : Type*} [Fintype X] {q M : ℕ} (hq : 0 < q)
    (hX : Fintype.card X = q) (hM : q ∣ M)
    (C B : Finset ℕ) (F : X → Finset ℕ) (hc : C ⊆ range M) (hb : B ⊆ C)
    (hall : ∀ i, B ⊆ F i)
    (hlift : ∀ y ∈ C, y ∉ B → q ∣ y ∧
      ∃ i, ∀ z < M, q * z ≡ y [MOD M] → z ∈ F i ∧ z ∉ B) :
    q * C.card ≤ ∑ i, (F i).card := by
  classical
  let L := M / q
  have hql : q * L = M := Nat.mul_div_cancel' hM
  have hz (y : ℕ) (hy : y ∈ C \ B) : y / q < L := by
    rw [Nat.div_lt_iff_lt_mul hq, mul_comm, hql]
    exact mem_range.mp (hc (mem_sdiff.mp hy).1)
  have he (y : ℕ) (hy : y ∈ C \ B) : q * (y / q) = y :=
    Nat.mul_div_cancel' (hlift y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2).1
  let W := univ.biUnion fun i => F i \ B
  have hcard : ((C \ B) ×ˢ range q).card ≤ W.card := by
    refine card_le_card_of_injOn (fun a => a.1 / q + L * a.2) ?_ ?_
    · rintro ⟨y, k⟩ h
      obtain ⟨hy, hk⟩ := mem_product.mp h
      obtain ⟨_, i, hi⟩ := hlift y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
      refine mem_biUnion.mpr ⟨i, mem_univ i, mem_sdiff.mpr (hi _ ?_ ?_)⟩
      · change y / q + L * k < M
        calc
          _ < L + L * k := Nat.add_lt_add_right (hz y hy) _
          _ = L * (k + 1) := by rw [Nat.mul_succ, add_comm]
          _ ≤ L * q := Nat.mul_le_mul_left L (mem_range.mp hk)
          _ = M := (mul_comm L q).trans hql
      · change q * (y / q + L * k) ≡ y [MOD M]
        rw [mul_add, he y hy, ← mul_assoc, hql, mul_comm M k, Nat.add_mul_modulus_modEq_iff]
    · rintro ⟨y, k⟩ h ⟨y', k'⟩ h' e
      obtain ⟨hy, _⟩ := mem_product.mp h
      obtain ⟨hy', _⟩ := mem_product.mp h'
      change y / q + L * k = y' / q + L * k' at e
      have hm := congrArg (· % L) e
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hz y hy),
        Nat.mod_eq_of_lt (hz y' hy')] at hm
      have ey := (he y hy).symm.trans ((congrArg (q * ·) hm).trans (he y' hy'))
      have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (hz y hy)
      rw [hm] at e
      exact Prod.ext ey (Nat.eq_of_mul_eq_mul_left hL (Nat.add_left_cancel e))
  rw [card_product, card_range, mul_comm] at hcard
  have hs : q * (C \ B).card ≤ ∑ i, (F i \ B).card := hcard.trans card_biUnion_le
  have heq : ∑ i, (F i).card = (∑ i, (F i \ B).card) + q * B.card := by
    have eq (i : X) : (F i).card = (F i \ B).card + B.card :=
      (card_sdiff_add_card_eq_card (hall i)).symm
    simp_rw [eq]
    rw [sum_add_distrib, sum_const, card_univ, hX, smul_eq_mul]
  rw [heq, ← card_sdiff_add_card_eq_card hb, mul_add]
  exact Nat.add_le_add_right hs _

end HerzogSchonheim
