/- A clause is a bit set. Positions 2i and 2i+1 are complementary.
   Valuations use the odd positions for negatives. -/
namespace Rota.Resolution

def Holds (v : Nat → Prop) (c : Nat) : Prop :=
  ∃ i, c.testBit i = true ∧ (if i.testBit 0 then ¬ v (i >>> 1) else v (i >>> 1))

/-- Toggling missing pivot bits merely weakens the resulting clause. -/
def cut (a b k : Nat) : Nat :=
  Nat.lor (Nat.xor a (Nat.shiftLeft 1 k)) (Nat.xor b (Nat.shiftLeft 1 (Nat.xor k 1)))

theorem resolve (v : Nat → Prop) (a b k : Nat) (ha : Holds v a) (hb : Holds v b) :
    Holds v (cut a b k) := by
  obtain ⟨i, hi, hvi⟩ := ha
  obtain ⟨j, hj, hvj⟩ := hb
  by_cases e : k = i
  · subst i
    by_cases f : k ^^^ 1 = j
    · subst j
      rw [Nat.testBit_xor, Nat.shiftRight_xor_distrib] at hvj
      have h : (1 : Nat).testBit 0 = true := rfl
      have h' : (1 : Nat) >>> 1 = 0 := rfl
      rw [h, h', Nat.xor_zero] at hvj
      cases he : k.testBit 0 <;> simp [he] at hvj hvi <;> contradiction
    · refine ⟨j, ?_, hvj⟩
      change ((a ^^^ (1 <<< k)) ||| (b ^^^ (1 <<< (k ^^^ 1)))).testBit j = true
      simp [Nat.testBit_or, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, f, hj]
  · refine ⟨i, ?_, hvi⟩
    change ((a ^^^ (1 <<< k)) ||| (b ^^^ (1 <<< (k ^^^ 1)))).testBit i = true
    simp [Nat.testBit_or, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, e, hi]

theorem empty (v : Nat → Prop) (h : Holds v 0) : False := by
  obtain ⟨_, h, _⟩ := h
  simp at h

theorem save (v : Nat → Prop) (a : Nat) (h : Holds v a) : Holds v a := h

end Rota.Resolution
