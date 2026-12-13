module

public import HerzogSchonheim.SevenLookup

/-! # The lookup addresses index the full alternating group -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open Subgroup Equiv Perm

def five : Alt7 :=
  ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4, by
    apply mem_alternatingGroup.mpr
    simp⟩

def seven : Alt7 :=
  ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6, by
    apply mem_alternatingGroup.mpr
    simp⟩

theorem word_one : word 1 = 1754760 := rfl
theorem word_five : word five = 1738961 := by decide +kernel
theorem word_seven : word seven = 219345 := by decide +kernel

theorem five_order : orderOf five = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply word_injective
    simp only [show (5:ℕ) = Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) from rfl,
      pow_succ, pow_zero, word_mul, word_five, word_one]
    decide +kernel
  intro he
  have := word_five
  rw [he, word_one] at this
  contradiction

theorem seven_order : orderOf seven = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply word_injective
    simp only [show (7:ℕ) = Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) from rfl,
      pow_succ, pow_zero, word_mul, word_seven, word_one]
    decide +kernel
  intro he
  have := word_seven
  rw [he, word_one] at this
  contradiction

theorem generated (P : Alt7 → Prop) (h : P 1) (u : ∀ x, P x → P (x*five))
    (v : ∀ x, P x → P (x*seven)) (x : Alt7) : P x := by
  let S : Set Alt7 := {five,seven}
  have ht : closure S = ⊤ := by
    apply seven_full
    · rw [← five_order]
      exact (closure S).orderOf_dvd_natCard (subset_closure (by simp [S]))
    have hd := (closure S).orderOf_dvd_natCard (show seven ∈ closure S from subset_closure (by simp [S]))
    rwa [seven_order] at hd
  have step (x : Alt7) (y : Alt7) (hy : y ∈ S) (hx : P x) : P (x*y) := by
    rcases (show y = five ∨ y = seven by simpa [S] using hy) with rfl|rfl
    · exact u x hx
    exact v x hx
  refine closure_induction_right (p := fun g _ => P g) h (fun x _ => step x) ?_
    (show x ∈ closure S by rw [ht];trivial)
  intro x _ y hy hx
  have hp (i : ℕ) : P (x*y^i) := by
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ,← mul_assoc];exact step _ _ hy ih
  have he : y ^ (orderOf y - 1) = y⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos y), pow_orderOf_eq_one]
  rw [← he]
  exact hp _

def idx (x : Alt7) : ℕ := addr (word x)

theorem index_spec (x : Alt7) : idx x < 2520 ∧ atWord (idx x) = word x := by
  have hh (x : Alt7) : within (word x) = true := by
    apply generated (P := fun y => within (word y) = true)
    · rw [word_one];decide +kernel
    · intro a ha
      rw [word_mul,word_five]
      simp only [within,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at ha
      have := (Bool.and_eq_true _ _).mp ((every_iff _ _).mp test_full _ ha.1)
      have := ((Bool.and_eq_true _ _).mp this.1).1
      rwa [ha.2] at this
    intro a ha
    rw [word_mul,word_seven]
    simp only [within,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at ha
    have := (Bool.and_eq_true _ _).mp ((every_iff _ _).mp test_full _ ha.1)
    have := ((Bool.and_eq_true _ _).mp this.1).2
    rwa [ha.2] at this
  simpa only [idx,within,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] using hh x

theorem idx_lt (x : Alt7) : idx x < 2520 := (index_spec x).1
theorem idx_injective : Function.Injective idx := by
  intro a b h
  apply word_injective
  rw [← (index_spec a).2,← (index_spec b).2,h]

theorem exists_idx {i : ℕ} (hi : i < 2520) : ∃ x : Alt7, idx x = i := by
  let f : Alt7 → Fin 2520 := fun x => ⟨idx x,idx_lt x⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => idx_injective (congrArg Fin.val h),by rw [← Nat.card_eq_fintype_card,
      seven_card,Fintype.card_fin]⟩
  obtain ⟨x,hx⟩ := hf.2 ⟨i,hi⟩
  exact ⟨x,congrArg Fin.val hx⟩

theorem idx_one : idx 1 = 0 := by rw [idx,word_one];decide +kernel

theorem idx_mul (a b : Alt7) : idx (a*b) = times (idx a) (idx b) := by
  rw [times,(index_spec a).2,(index_spec b).2,← word_mul];rfl

theorem idx_inv (a : Alt7) : idx a⁻¹ = back (idx a) := by
  have hh := (every_iff _ _).mp test_full _ (idx_lt a)
  simp only [test,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hh
  obtain ⟨b,hb⟩ := exists_idx hh.2.1
  have he := hh.2.2
  rw [← hb,(index_spec a).2,(index_spec b).2,← word_mul,← word_one] at he
  rw [← hb,eq_inv_of_mul_eq_one_right (word_injective he)]

end HerzogSchonheim.Exponents.Alt7
