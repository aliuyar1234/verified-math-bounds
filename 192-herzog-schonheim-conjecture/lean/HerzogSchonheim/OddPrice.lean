module

public import HerzogSchonheim.KernelPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Odd local indices with an even ambient order -/

public section
namespace HerzogSchonheim
open Finset
universe u v
variable {n : ℕ} {D : Finset ℕ}

theorem odd_price (W : TailData n 20) (hd : ∀ d ∈ D, d ∣ n)
    (hm : ∀ d ∈ D, 5 ≤ d) (ho : ∀ d ∈ D, ¬2 ∣ d)
    (hc : ∀ d ∈ D, ∀ e ∈ D, ¬d.Coprime e) :
    cost n D ≤ rate n := by
  have hr := W.rate_floor
  by_cases h : ∃ q, q.Prime ∧ ∀ d ∈ D, q ∣ d
  · obtain ⟨q,hq,h⟩ := h
    by_cases h3 : q = 3
    · subst q
      let E : Finset ℕ := {3,6,12,24}
      have he : ∀ e ∈ E, e ∣ 30^8 ∧ 3 ∣ e ∧ 0 < e := by unfold E;decide
      have hh : ∀ e ∈ E, ∀ d ∈ range (e+1), 5 ≤ d → ¬2 ∣ d → ¬d ∣ e := by
        unfold E; decide
      have hs := cost_add W.pos hd (E := E) (fun e h => (he e h).1.trans W.pad)
        (fun e he' d h' hde => hh e he' d (mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_of_dvd (he e he').2.2 hde))) (hm d h') (ho d h') hde)
      have hu : cost n (D ∪ E) ≤ cost n {3} := cost_cover n fun d h' =>
        ⟨3,mem_singleton_self _,(mem_union.mp h').elim (h d) (fun hd' => (he d hd').2.1)⟩
      rw [cost_one W.pos (dvd_trans (by decide) W.pad)] at hu
      norm_num [E,Finset.sum_insert] at hs hu
      linarith
    rcases D.eq_empty_or_nonempty with hD | ⟨d,hD⟩
    · simp [cost,hits,hD]
      linarith
    have h2 : q ≠ 2 := fun e => ho d hD (e ▸ h d hD)
    have h4 : q ≠ 4 := fun e => absurd (e ▸ hq : Nat.Prime 4) (by decide)
    have h5 : 5 ≤ q := by have := hq.two_le;omega
    have hh := cost_bound_sum W.pos hd (E := {q}) (fun d h' => ⟨q,mem_singleton_self _,h d h'⟩)
    rw [sum_singleton] at hh
    linarith [inv_anti₀ (by norm_num : (0:ℚ)<5) (show (5:ℚ) ≤ q by exact_mod_cast h5)]
  have ht := two_factors hm hc h
  let E : Finset ℕ := {3,6,9,12,18,24}
  have he : ∀ e ∈ E, e ∣ 30^8 ∧ 3 ∣ e ∧ 0 < e := by unfold E;decide
  have hh : ∀ e ∈ E, ∀ d ∈ range (e+1), 5 ≤ d → ¬2 ∣ d → d ∣ e → d ∣ 9 := by
    unfold E; decide
  have hu : ∀ e ∈ E, ∀ d ∈ D, ¬d ∣ e := by
    intro e he' d hd' hde
    have h9 := hh e he' d (mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_dvd (he e he').2.2 hde))) (hm d hd') (ho d hd') hde
    obtain ⟨p,q,hp,hq,hne,hp',hq'⟩ := ht d hd'
    have h3 (p : ℕ) (hp : p.Prime) (hp' : p ∣ d) : p = 3 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (hp.dvd_of_dvd_pow (show p ∣ 3^2 from hp'.trans h9))
    exact hne ((h3 _ hp hp').trans (h3 _ hq hq').symm)
  have hs := cost_add W.pos hd (E := E) (fun e h => (he e h).1.trans W.pad) hu
  have hb : ∀ d ∈ D ∪ E, 3 ∣ d ∨ (1 ∣ d ∧ doubleTail n d) := by
    intro d h'
    rcases mem_union.mp h' with hd' | he'
    · by_cases h3 : 3 ∣ d
      · exact .inl h3
      have mem (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) : p ∈ tailPrimes n :=
        mem_erase.mpr ⟨fun e => h3 (e ▸ hpd),mem_erase.mpr ⟨fun e => ho d hd' (e ▸ hpd),
          hp.mem_primeFactors (hpd.trans (hd d hd')) W.pos.ne'⟩⟩
      obtain ⟨p,q,hp,hq,hne,hp',hq'⟩ := ht d hd'
      exact .inr ⟨one_dvd _,p,mem p hp hp',q,mem q hq hq',hne,hp',hq'⟩
    exact .inl (he d he').2.1
  have hx := doubleTail_cost W.pos (dvd_trans (by decide) W.pad) (.inr rfl)
    (one_dvd n) (.inl rfl) hb
  norm_num [E,Finset.sum_insert] at hs hx
  rcases W.bands with ⟨he,_⟩ | ⟨_,_,_,ha⟩ | ⟨_,_,ha⟩ <;> first | contradiction | linarith

end HerzogSchonheim
