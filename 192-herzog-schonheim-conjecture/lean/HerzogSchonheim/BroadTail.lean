module

public import HerzogSchonheim.Tail
import all HerzogSchonheim.SparseCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tail estimates for four or five primes, including two, three and five -/

@[expose] public section
namespace HerzogSchonheim
open Finset

/-- At seven the threshold is 13. At every larger prime it is 20. -/
structure TailData (n m : ℕ) : Prop where
  pos : 0 < n
  pad : 30^8 ∣ n
  bands : (m = 13 ∧ 8/35 ≤ rate n ∧ 34/35 ≤ sparseRate (tailPrimes n)) ∨
    (m = 20 ∧ 7 ∣ n ∧ 16/77 ≤ rate n ∧ 52/55 ≤ sparseRate (tailPrimes n)) ∨
    (m = 20 ∧ 32/143 ≤ rate n ∧ 688/715 ≤ sparseRate (tailPrimes n))

private theorem tail_bands {n : ℕ} (hn : 0 < n) (h30 : 30 ∣ n)
    (hc : n.primeFactors.card ≤ 5) :
    rate n = 1/3 * emptyRate (tailPrimes n) ∧
    ((n.primeFactors.card ≤ 4 → Band (tailPrimes n) (24/35) (34/35)) ∧
      Band (tailPrimes n) (48/77) (52/55) ∧
      (¬7 ∣ n → Band (tailPrimes n) (96/143) (688/715))) := by
  have h2 := Nat.prime_two.mem_primeFactors (dvd_trans (by decide : 2 ∣ 30) h30) hn.ne'
  have h3 := Nat.prime_three.mem_primeFactors (dvd_trans (by decide : 3 ∣ 30) h30) hn.ne'
  have h3' : 3 ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,h3⟩
  have h5 : 5 ∈ tailPrimes n := mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,
    (show Nat.Prime 5 by decide).mem_primeFactors (dvd_trans (by decide) h30) hn.ne'⟩⟩
  have he : rate n = 1/3 * emptyRate (tailPrimes n) := by
    unfold rate tailPrimes emptyRate
    rw [← mul_prod_erase _ _ h2,← mul_prod_erase _ _ h3']
    push_cast
    ring
  have hs : (tailPrimes n).card = n.primeFactors.card - 2 := by
    unfold tailPrimes
    rw [card_erase_of_mem h3',card_erase_of_mem h2]
    omega
  have hpr (p : ℕ) (h : p ∈ tailPrimes n) : p.Prime ∧ 5 ≤ p := by
    obtain ⟨hp,_,h2,h3⟩ := tail_mem h
    have := hp.two_le
    have h4 : p ≠ 4 := fun e => absurd (e ▸ hp : Nat.Prime 4) (by decide)
    exact ⟨hp,by omega⟩
  have h11 : Floor 11 1 (10/11) 1 := by
    apply floor_step (floor_zero 12) <;> first | decide | norm_num
  have h7 : Floor 7 2 (60/77) (76/77) := by
    apply floor_step h11 <;> first | decide | norm_num
  have h : Floor 5 3 (48/77) (52/55) := by
    apply floor_step h7 <;> first | decide | norm_num
  have ht := h _ (show (tailPrimes n).card ≤ 3 by omega) hpr
  refine ⟨he,?_,ht,?_⟩
  · intro hc'
    have h₇ : Floor 7 1 (6/7) 1 := by
      apply floor_step (floor_zero 8) <;> first | decide | norm_num
    have h₅ : Floor 5 2 (24/35) (34/35) := by
      apply floor_step h₇ <;> first | decide | norm_num
    exact h₅ _ (by omega) hpr
  intro hn7
  have hq (q : ℕ) (hq : q ∈ (tailPrimes n).erase 5) : q.Prime ∧ 11 ≤ q := by
    obtain ⟨h5q,hq⟩ := mem_erase.mp hq
    have h7q : q ≠ 7 := fun e => hn7 (e ▸ (tail_mem hq).2.1)
    have hsm : ∀ t ∈ Ico 5 11, Nat.Prime t → t = 5 ∨ t = 7 := by decide
    obtain ⟨hqq,h5'⟩ := hpr q hq
    exact ⟨hqq,le_of_not_gt fun hlt => (hsm q (mem_Ico.mpr ⟨h5',hlt⟩) hqq).elim h5q h7q⟩
  have hb := floor11 _ (by rw [card_erase_of_mem h5];omega) hq
  have hu := band_insert hb (notMem_erase 5 _) (by decide : 1 ≤ 5) le_rfl (by norm_num) (by norm_num)
  rw [insert_erase h5] at hu
  obtain ⟨hu₁,hu₂⟩ := hu
  push_cast at hu₁ hu₂
  exact ⟨by linarith,by linarith⟩

theorem make_tail {n : ℕ} (hn : 0 < n) (h30 : 30^8 ∣ n)
    (hc : n.primeFactors.card ≤ 5) :
    TailData n 20 ∧ (n.primeFactors.card ≤ 4 → TailData n 13) := by
  obtain ⟨he,ha,⟨hb,hb'⟩,hc'⟩ := tail_bands hn (dvd_trans (by decide) h30) hc
  constructor
  · refine ⟨hn,h30,Or.inr ?_⟩
    by_cases h : 7 ∣ n
    · exact .inl ⟨rfl,h,by linarith,hb'⟩
    obtain ⟨hu,hv⟩ := hc' h
    exact .inr ⟨rfl,by linarith,hv⟩
  intro h
  obtain ⟨hu,hv⟩ := ha h
  exact ⟨hn,h30,.inl ⟨rfl,by linarith,hv⟩⟩

namespace TailData
variable {n m : ℕ} {D : Finset ℕ} (W : TailData n m)
include W

theorem rate_floor : 16/77 ≤ rate n := by
  rcases W.bands with ⟨_,h,_⟩ | ⟨_,_,h,_⟩ | ⟨_,h,_⟩ <;> linarith

theorem mlo : 13 ≤ m := by
  rcases W.bands with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

theorem cross (hd : ∀ d ∈ D, d ∣ n) (hm : ∀ d ∈ D, m ≤ d)
    {q : ℕ} (hq : q ∈ tailPrimes n) (h : ∀ d ∈ D, 6 ∣ d ∨ q ∣ d) :
    cost n D ≤ rate n := by
  obtain ⟨hp,hqn,h2,h3⟩ := tail_mem hq
  have h6q : Nat.Coprime 6 q := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
    intro he
    rcases hp.dvd_mul.mp (show q ∣ 2*3 from he) with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  have hc := cost_two W.pos (h6q.mul_dvd_of_dvd_of_dvd (dvd_trans (by decide) W.pad) hqn)
  have hh (E : Finset ℕ) (he : ∀ e ∈ E, e ∣ n ∧ 0 < e ∧ e < m ∧ (6 ∣ e ∨ q ∣ e)) :
      cost n D + rate n * ∑ e ∈ E, (e:ℚ)⁻¹ ≤
        (6:ℚ)⁻¹ + (q:ℚ)⁻¹ - ((6:ℚ)*q)⁻¹ := by
    have hu := cost_add W.pos hd (E := E) (fun e h => (he e h).1)
      (fun e h d hd' hde => (he e h).2.2.1.not_ge ((hm d hd').trans
        (Nat.le_of_dvd (he e h).2.1 hde)))
    exact hu.trans ((cost_cover n (E := {6,q}) (by
      intro d h'
      simpa using (mem_union.mp h').elim (h d) (fun ht => (he d ht).2.2.2))).trans hc)
  have hl := W.mlo
  by_cases h5 : q = 5
  · subst q
    by_cases h20 : m = 20
    · subst m
      have hE : ∀ e ∈ ({6,12,5,10,15} : Finset ℕ),
          e ∣ 30^8 ∧ 0 < e ∧ e < 20 ∧ (6 ∣ e ∨ 5 ∣ e) := by decide
      have hu := hh {6,12,5,10,15} (fun e h => ⟨(hE e h).1.trans W.pad,(hE e h).2⟩)
      norm_num [Finset.sum_insert] at hu
      linarith [W.rate_floor]
    have hE : ∀ e ∈ ({6,12,5,10} : Finset ℕ),
        e ∣ 30^8 ∧ 0 < e ∧ e < 13 ∧ (6 ∣ e ∨ 5 ∣ e) := by decide
    have hu := hh {6,12,5,10} (fun e h => ⟨(hE e h).1.trans W.pad,(hE e h).2.1,
      (hE e h).2.2.1.trans_le hl,(hE e h).2.2.2⟩)
    norm_num [Finset.sum_insert] at hu
    rcases W.bands with ⟨_,ha,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> first | contradiction | linarith
  by_cases h7 : q = 7
  · subst q
    have hu := hh {6,12,7} (by
      intro e he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨dvd_trans (by decide) W.pad,by decide,by omega,by decide⟩
      · exact ⟨dvd_trans (by decide) W.pad,by decide,by omega,by decide⟩
      exact ⟨hqn,by decide,by omega,by decide⟩)
    norm_num [Finset.sum_insert] at hu
    linarith [W.rate_floor]
  have small : ∀ t ∈ range 11, Nat.Prime t → t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by decide
  have h11 : 11 ≤ q := by
    by_contra! h
    have := small q (mem_range.mpr h) hp
    omega
  have hu := hh {6,12} (by
    intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl | rfl <;> exact ⟨dvd_trans (by decide) W.pad,by decide,by omega,.inl (by decide)⟩)
  norm_num [Finset.sum_insert,mul_inv_rev] at hu
  have hh' : (11:ℚ) ≤ q := by exact_mod_cast h11
  linarith [inv_anti₀ (by norm_num : (0:ℚ) < 11) hh',W.rate_floor]

end TailData
end HerzogSchonheim
