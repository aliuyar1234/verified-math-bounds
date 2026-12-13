module

public import HerzogSchonheim.Sieve
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Four small-degree tests avoiding subgroup classification -/

@[expose] public section
namespace HerzogSchonheim
open Finset

structure Window (n : ℕ) (D : Finset ℕ) : Prop where
  pos : 0 < n
  pad : 6^6 ∣ n
  no5 : ¬5 ∣ n
  div : ∀ d ∈ D, d ∣ n
  five : ∀ d ∈ D, 5 ≤ d
  link : Linked D
  low : 240/1001 ≤ rate n

namespace Window
variable {n : ℕ} {D : Finset ℕ} (W : Window n D)
include W

theorem pair (m : ℕ) (hm : m ∈ D) (d : ℕ) (hd : d ∈ D) : ¬m.Coprime d := by
  obtain ⟨_,_,hk,_,hn,_⟩ := W.link m hm d hd
  exact fun hc => hn (hc.coprime_dvd_right hk)

theorem power {m p k : ℕ} (hm : m ∈ D) (hp : p.Prime) (he : m = p ^ k)
    (d : ℕ) (hd : d ∈ D) : p ∣ d := by
  obtain ⟨q,hq,hqm,hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.pair m hm d hd)
  rw [he] at hqm
  rwa [← (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqm)]

theorem miss_six (hm : 6 ∉ D) (d : ℕ) (h : d ∈ D) : ¬d ∣ 6 := by
  have hd := W.five d h
  have he : d ≠ 6 := fun e => hm (e ▸ h)
  intro h6
  have hh : ∀ k ∈ range 7, 5 ≤ k → k ∣ 6 → k = 6 := by decide
  exact he (hh d (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h6))) hd h6)

omit W in
private theorem r6 : rate 6 = 1/3 := by
  rw [rate, show 6 = 2 * 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
    (show Nat.Prime 2 by decide).primeFactors, (show Nat.Prime 3 by decide).primeFactors]
  norm_num [Finset.prod_insert]

omit W in
private theorem r42 : rate 42 = 2/7 := by
  rw [rate, show 42 = 2 * 3 * 7 by decide, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    (show Nat.Prime 2 by decide).primeFactors, (show Nat.Prime 3 by decide).primeFactors, (show Nat.Prime 7 by decide).primeFactors]
  norm_num [Finset.prod_insert]

omit W in
private theorem r462 : rate 462 = 20/77 := by
  rw [rate, show 462 = 2 * 3 * 7 * 11 by decide, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    (show Nat.Prime 2 by decide).primeFactors, (show Nat.Prime 3 by decide).primeFactors, (show Nat.Prime 7 by decide).primeFactors, (show Nat.Prime 11 by decide).primeFactors]
  norm_num [Finset.prod_insert]

theorem six (hm : 6 ∈ D) : cost n D ≤ rate n := by
  by_cases h : 9 ∈ D
  · have hh := projected_price W.pos W.no5 W.div W.link hm (t := 6) (by decide)
      (by decide) ((by decide : 3 ∣ 6^6).trans W.pad)
      (W.power h Nat.prime_three (by decide : 9 = 3^2)) {3} ∅
      (fun e he => by
        obtain rfl := mem_singleton.mp he
        exact ⟨dvd_trans (by decide) W.pad,by decide,by decide⟩)
      (by simp) (by decide) (by simp) (by simp)
    rw [r6] at hh
    norm_num at hh
    linarith [W.low]
  have miss (d : ℕ) (hd : d ∈ D) (h9 : d ∣ 9) : False := by
    have hu : ∀ k ∈ range 10, 5 ≤ k → k ∣ 9 → k = 9 := by decide
    exact h ((hu d (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h9)))
      (W.five d hd) h9) ▸ hd)
  have he : ∀ e ∈ ({1,2,3,4,8} : Finset ℕ), e ∣ 6^6 ∧ e ∣ 6^4 ∧ 1 ∣ e := by decide
  have hh := projected_price W.pos W.no5 W.div W.link hm (t := 6) (by decide)
    (by decide) (one_dvd n) (fun _ _ => one_dvd _) {1,2,3,4,8} {9}
    (fun e h => ⟨(he e h).1.trans W.pad,(he e h).2⟩)
    (fun i hi => by obtain rfl := mem_singleton.mp hi; exact ⟨dvd_trans (by decide) W.pad,by decide⟩)
    (by decide) (by decide) (fun i hi => by obtain rfl := mem_singleton.mp hi; exact miss)
  rw [r6] at hh
  norm_num [Finset.sum_insert] at hh
  linarith [W.low]

theorem eight (hm : 8 ∈ D) : cost n D ≤ rate n := by
  have he : ∀ e ∈ ({2,4,6} : Finset ℕ), e ∣ 6^6 ∧ e ∣ 42^4 ∧ 2 ∣ e := by decide
  have hh := projected_price W.pos W.no5 W.div W.link hm (t := 42) (by decide)
    (by decide) ((by decide : 2 ∣ 6^6).trans W.pad)
    (W.power hm Nat.prime_two (by decide : 8 = 2^3)) {2,4,6} ∅
    (fun e h => ⟨(he e h).1.trans W.pad,(he e h).2⟩) (by simp) (by decide) (by simp) (by simp)
  rw [r42] at hh
  norm_num [Finset.sum_insert] at hh
  linarith [W.low]

theorem twelve (h6 : 6 ∉ D) (h8 : 8 ∉ D) (hm : 12 ∈ D) (hev : ∀ d ∈ D, 2 ∣ d) :
    cost n D ≤ rate n := by
  have he : ∀ e ∈ ({2,4} : Finset ℕ), e ∣ 6^6 ∧ e ∣ 462^4 ∧ 2 ∣ e := by decide
  have hh := projected_price W.pos W.no5 W.div W.link hm (t := 462) (by decide)
    (by decide) ((by decide : 2 ∣ 6^6).trans W.pad) hev {2,4} {6,8}
    (fun e h => ⟨(he e h).1.trans W.pad,(he e h).2⟩)
    (fun i hi => by
      have hh : ∀ j ∈ ({6,8} : Finset ℕ), j ∣ 6^6 ∧ 2 ∣ j := by decide
      exact ⟨(hh i hi).1.trans W.pad,(hh i hi).2⟩)
    (by decide) (by decide) (by
      intro i hi d hd hdi
      have hh : ∀ j ∈ ({6,8} : Finset ℕ), ∀ k ∈ range (j+1), 5 ≤ k → k ∣ j → k = 6 ∨ k = 8 :=
        by decide
      have hu : 0 < i := by simp at hi; omega
      rcases hh i hi d (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hu hdi)))
          (W.five d hd) hdi with rfl | rfl
      · exact h6 hd
      · exact h8 hd)
  rw [r462] at hh
  norm_num [Finset.sum_insert] at hh
  linarith [W.low]

end Window
end HerzogSchonheim
