import FugledeCyclic.PrimeCut
import FugledeCyclic.GramElimination

namespace FugledeCyclic
open Finset
variable {N p m : ℕ} [NeZero N] [NeZero p] {A B : Finset (ZMod N)}

omit [NeZero p] in
theorem phase_product (a b x y z : ZMod N) (p : ℕ) :
    charPair N a (p • (x-z)) * charPair N b (p • (z-y)) =
      charPair N z (p • (b-a)) *
        (charPair N a (p • x) * charPair N b (p • (-y))) := by
  simp only [charPair_std, ← AddChar.map_add_eq_mul,nsmul_eq_mul]
  congr 1
  ring

omit [NeZero p] in
theorem partialGram_sq (hp : p.Prime) (he : N = m*p) (hm : p.Coprime m)
    (h : IsSpectralPair N A B) (t : ZMod p) (x y : ZMod N) :
    ∑ z : B, partialGram p A t (x-z.val) * partialGram p A t (z.val-y) =
      (B.card : ℂ) * partialGram p A t (x-y) := by
  let C := cut p A t
  have hc (a b : ZMod N) (ha : a ∈ C) (hb : b ∈ C) (hne : b ≠ a) :
      ∑ z ∈ B, charPair N z (p • (b-a)) = 0 := by
    obtain ⟨ha',ha''⟩ := mem_filter.mp ha
    obtain ⟨hb',hb''⟩ := mem_filter.mp hb
    exact same_block_zero hp he hm (hb''.trans ha''.symm) (h.symm.2.2 _ hb' _ ha' hne)
  have heq (a : ZMod N) (ha : a ∈ C) :
      ∑ b ∈ C, ∑ z ∈ B, charPair N a (p • (x-z)) * charPair N b (p • (z-y)) =
      (B.card : ℂ) * charPair N a (p • (x-y)) := by
    rw [sum_eq_single_of_mem a ha]
    · have hcomb (z : ZMod N) : charPair N a (p • (x-z)) * charPair N a (p • (z-y)) =
          charPair N a (p • (x-y)) := by
        rw [← charPair_add, ← smul_add, sub_add_sub_cancel]
      simp only [hcomb,sum_const]; rw [nsmul_eq_mul]
    · intro b hb hne
      simp only [phase_product, ← sum_mul,hc a b ha hb hne,zero_mul]
  rw [sum_coe_sort B (fun z => partialGram p A t (x-z) * partialGram p A t (z-y))]
  unfold partialGram
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  exact heq a ha

theorem orthRed_prime [NeZero m] (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p) (hm : p.Coprime m) (h : IsSpectralPair N A B) (hk : ¬p ∣ B.card) :
    OrthRed m A B := by
  let Q : ZMod p → B → B → ℂ := fun t x y => partialGram p A t (x.val-y.val)
  let u := fun x : B => red p x.val
  have hmem (i j : B) : Q 0 i j ∈ charRing N :=
    Subalgebra.sum_mem _ (fun a _ => char_mem _ _)
  have hsq (t : ZMod p) (i j : B) : ∑ a, Q t i a * Q t a j = (B.card : ℂ) * Q t i j :=
    partialGram_sq hp he hm h t i.val j.val
  have hoff (t : ZMod p) (i j : B) (hu : u i ≠ u j) : Q t i j = Q 0 i j := by
    have hx : red p (i.val-j.val) ≠ 0 := by
      rw [red_sub (show p ∣ N by rw [he]; exact dvd_mul_left _ _)]
      exact sub_ne_zero.mpr hu
    have hne : i.val ≠ j.val := fun e => hu (congrArg (red p) e)
    have hw := cut_weight hp he hm hx (h.2.2 _ i.property _ j.property hne)
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0)
      ((hw t).trans (hw 0).symm)
  have hdiag (i j : B) (hu : u i = u j) :
      ∑ t, Q t i j = if i = j then (B.card : ℂ) else 0 := by
    unfold Q
    rw [sum_partialGram]
    by_cases hne : i = j
    · subst j; simp [h.2.1]
    · simp only [hne,↓reduceIte]
      exact same_block_zero hp he hm hu
        (h.2.2 _ i.property _ j.property (fun e => hne (Subtype.ext e)))
  intro x hx y hy hne
  have hh := gram_elimination hp hp2 hk u Q hmem hsq hoff hdiag ⟨x,hx⟩ ⟨y,hy⟩
    (fun e => hne (congrArg Subtype.val e))
  have hd : m ∣ N := ⟨p,he⟩
  unfold Q at hh
  rw [sum_partialGram] at hh
  simpa only [charPair_red (he.trans (mul_comm ..)),red_sub hd] using hh

omit [NeZero p] in
theorem project_prime [NeZero m] (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p) (hm : p.Coprime m) (h : IsSpectralPair N A B) (hk : ¬p ∣ A.card) :
    Projects m A B := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact Projects.of_orth h (orthRed_prime hp hp2 he hm h (h.2.1 ▸ hk))
    (orthRed_prime hp hp2 he hm h.symm hk)

end FugledeCyclic
