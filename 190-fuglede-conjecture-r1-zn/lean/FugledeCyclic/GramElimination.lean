import FugledeCyclic.Descent

namespace FugledeCyclic
open Finset
variable {N p k : ℕ} [NeZero N] [NeZero p] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- At exponent one the sum of the diagonal blocks is kI. This gives
equation (4) directly by summing the quadratic identities entry by entry. -/
theorem gram_elimination (hp : p.Prime) (hp2 : 2 < p) (hk : ¬p ∣ k)
    (u : ι → ZMod p) (Q : ZMod p → ι → ι → ℂ)
    (hmem : ∀ i j, Q 0 i j ∈ charRing N)
    (hsq : ∀ t i j, ∑ a, Q t i a * Q t a j = (k : ℂ) * Q t i j)
    (hoff : ∀ t i j, u i ≠ u j → Q t i j = Q 0 i j)
    (hdiag : ∀ i j, u i = u j → ∑ t, Q t i j = if i = j then ↑k else 0) :
    ∀ i j, i ≠ j → ∑ t, Q t i j = 0 := by
  let E := fun i j => if u i = u j then 0 else Q 0 i j
  have hm (i j) : E i j ∈ charRing N := by
    unfold E
    split
    · exact zero_mem _
    · exact hmem i j
  have ho (t i j) (h : u i ≠ u j) : Q t i j = E i j := by
    simp only [E, h, ↓reduceIte,hoff t i j h]
  have hs (i j a) (h : u i ≠ u j) :
      ∑ t, Q t i a * Q t a j =
      (if i = a then (k : ℂ) * E a j else 0) + (if a = j then (k : ℂ) * E i a else 0)
      + (p : ℂ) * (E i a * E a j) := by
    by_cases hia : u i = u a
    · have haj : u a ≠ u j := hia ▸ h
      have hne : a ≠ j := fun e => haj (congrArg u e)
      simp only [fun t => ho t a j haj, ← sum_mul, hdiag i a hia]
      have h0 : E i a = 0 := by simp [E,hia]
      simp [h0,hne,ite_mul]
    by_cases haj : u a = u j
    · have hne : i ≠ a := fun e => hia (congrArg u e)
      simp only [fun t => ho t i a hia, ← mul_sum,hdiag a j haj]
      have h0 : E a j = 0 := by simp [E,haj]
      simp [h0,hne,mul_comm]
    have hne : i ≠ a := fun e => hia (congrArg u e)
    have hne' : a ≠ j := fun e => haj (congrArg u e)
    simp [fun t => ho t i a hia,fun t => ho t a j haj,hne,hne',ZMod.card]
  have he (i j) : E i j = 0 ∨
      (k : ℂ) * (p - 2 : ℂ) * E i j = p * ∑ a, E i a * E a j := by
    by_cases h : u i = u j
    · left; simp [E,h]
    right
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => hsq t i j)
    rw [sum_comm] at hh
    simp only [fun a => hs i j a h, sum_add_distrib, Fintype.sum_ite_eq,
      Fintype.sum_ite_eq', ← mul_sum, fun t => ho t i j h, sum_const, card_univ,
      ZMod.card,nsmul_eq_mul] at hh
    linear_combination -hh
  have hz := gram_descent hp hp2 hk E hm he
  intro i j hne
  by_cases h : u i = u j
  · simp [hdiag i j h,hne]
  · exact sum_eq_zero fun t _ => (ho t i j h).trans (hz i j)

end FugledeCyclic
