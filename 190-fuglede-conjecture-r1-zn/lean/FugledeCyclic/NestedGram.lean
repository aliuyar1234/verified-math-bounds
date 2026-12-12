import FugledeCyclic.Descent

namespace FugledeCyclic
open Finset
variable {N p k : ℕ} [NeZero N] [NeZero p] {ι α : Type} [Fintype ι] [DecidableEq α]

/-- Extension of the off-block identity to a proper parent projection.
The two absorption identities follow by inclusion of the column sets. -/
theorem nested_elimination (hp : p.Prime) (hp2 : 2 < p) (hk : ¬p ∣ k)
    (u : ι → α) (Q : ZMod p → ι → ι → ℂ) (S : ι → ι → ℂ)
    (hmem : ∀ i j, Q 0 i j ∈ charRing N)
    (hsq : ∀ t i j, ∑ a, Q t i a * Q t a j = (k : ℂ) * Q t i j)
    (hoff : ∀ t i j, u i ≠ u j → Q t i j = Q 0 i j)
    (hdiag : ∀ i j, u i = u j → ∑ t, Q t i j = S i j)
    (hs : ∀ i j, u i ≠ u j → S i j = 0)
    (hL : ∀ i j, ∑ a, S i a * Q 0 a j = (k : ℂ) * Q 0 i j)
    (hR : ∀ i j, ∑ a, Q 0 i a * S a j = (k : ℂ) * Q 0 i j) :
    ∀ t i j, u i ≠ u j → Q t i j = 0 := by
  let E := fun i j => if u i = u j then 0 else Q 0 i j
  have hm (i j) : E i j ∈ charRing N := by
    unfold E
    split
    · exact zero_mem _
    · exact hmem i j
  have ho (t i j) (h : u i ≠ u j) : Q t i j = E i j := by
    simp only [E, h, ↓reduceIte,hoff t i j h]
  have hsum (i j a) (h : u i ≠ u j) :
      ∑ t, Q t i a * Q t a j =
      S i a * Q 0 a j + Q 0 i a * S a j + (p : ℂ) * (E i a * E a j) := by
    by_cases hia : u i = u a
    · have haj : u a ≠ u j := hia ▸ h
      simp only [fun t => hoff t a j haj,← sum_mul,hdiag i a hia]
      simp [E,hia,hs a j haj]
    by_cases haj : u a = u j
    · simp only [fun t => hoff t i a hia, ← mul_sum,hdiag a j haj]
      simp [E,haj,hs i a hia]
    simp [fun t => hoff t i a hia,fun t => hoff t a j haj,hs i a hia,
      hs a j haj,E,hia,haj,ZMod.card]
  have he (i j) : E i j = 0 ∨
      (k : ℂ) * (p - 2 : ℂ) * E i j = p * ∑ a, E i a * E a j := by
    by_cases h : u i = u j
    · left; simp [E,h]
    right
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => hsq t i j)
    rw [sum_comm] at hh
    simp only [fun a => hsum i j a h, sum_add_distrib, hL, hR, ← mul_sum,
      fun t => ho t i j h, sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
    linear_combination -hh
  have hz := gram_descent hp hp2 hk E hm he
  exact fun t i j h => (ho t i j h).trans (hz i j)

end FugledeCyclic
