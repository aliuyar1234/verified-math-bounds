module

public import HerzogSchonheim.Tail
public import HerzogSchonheim.SmallAction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Mixed prime supports without five -/

public section
namespace HerzogSchonheim.Window
open Finset
variable {n : ℕ} {D : Finset ℕ} (W : Window n D)
include W

theorem no_power (hm : ¬∃ p, Nat.Prime p ∧ ∀ d ∈ D, p ∣ d)
    {p : ℕ} (hp : p.Prime) (k : ℕ) (d : ℕ) (hd : d ∈ D) (he : d ∣ p^k) : False := by
  refine hm ⟨p,hp,fun j hj => ?_⟩
  obtain ⟨q,hq,hqd,hqj⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.pair d hd j hj)
  rwa [← (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hqd.trans he))]

private theorem mixed_pair (hm : ¬∃ p, Nat.Prime p ∧ ∀ d ∈ D, p ∣ d)
    (h6 : 6 ∉ D) {p : ℕ} (hp : p ∈ tailPrimes n)
    (hcover : ∀ d ∈ D, 3 ∣ d ∨ p ∣ d) : cost n D ≤ rate n := by
  have hp7 := large_tail W.no5 hp
  obtain ⟨hp',hpn,_,hp3⟩ := tail_mem hp
  have h3n := dvd_trans (by decide : 3 ∣ 6^6) W.pad
  have hmul := ((Nat.coprime_primes Nat.prime_three hp').mpr hp3.symm).mul_dvd_of_dvd_of_dvd h3n hpn
  let E : Finset ℕ := {3,6,9,27,81}
  have se : ∀ d ∈ E, d ∣ 6^6 ∧ 3 ∣ d ∧ (d = 6 ∨ d ∣ 3^4) := by unfold E; decide
  have hep : p ∉ E := by
    intro he
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_three).mp
      (hp'.dvd_of_dvd_pow ((se p he).2.2.resolve_left (by omega))))
  have he : ∀ e ∈ insert p E, e ∣ n := by
    intro e h
    rcases mem_insert.mp h with rfl | hu
    · exact hpn
    exact (se e hu).1.trans W.pad
  have hmiss : ∀ e ∈ insert p E, ∀ d ∈ D, ¬d ∣ e := by
    intro e h d hd hde
    rcases mem_insert.mp h with rfl | hu
    · exact W.no_power hm hp' 1 d hd (by simpa using hde)
    rcases (se e hu).2.2 with rfl | h
    · exact W.miss_six h6 d hd hde
    exact W.no_power hm Nat.prime_three 4 d hd (hde.trans h)
  have hc : cost n (D ∪ insert p E) ≤ cost n {3,p} := by
    apply cost_cover
    intro d hd
    suffices 3 ∣ d ∨ p ∣ d by simpa using this
    rcases mem_union.mp hd with h | h
    · exact hcover d h
    rcases mem_insert.mp h with rfl | h
    · exact .inr dvd_rfl
    exact .inl (se d h).2.1
  have hb := ((cost_add W.pos W.div he hmiss).trans hc).trans (cost_two W.pos hmul)
  rw [sum_insert hep] at hb
  norm_num [E,Finset.sum_insert,mul_inv_rev] at hb
  have hl : (7:ℚ) ≤ p := by exact_mod_cast hp7
  have hu := inv_anti₀ (by norm_num : (0:ℚ) < 7) hl
  have hz : (0:ℚ) ≤ (p:ℚ)⁻¹ := by positivity
  linarith only [hb,W.low,hu,mul_le_mul_of_nonneg_right W.low hz]

private theorem odd_double (hm : ¬∃ p, Nat.Prime p ∧ ∀ d ∈ D, p ∣ d)
    (hp : ¬∃ p ∈ tailPrimes n, ∀ d ∈ D, 3 ∣ d ∨ p ∣ d)
    (d : ℕ) (hd : d ∈ D) (h2 : ¬2 ∣ d) :
    ∃ p ∈ tailPrimes n, ∃ q ∈ tailPrimes n, p ≠ q ∧ p ∣ d ∧ q ∣ d := by
  have find (a : ℕ) (ha : a ∈ D) (h3 : ¬3 ∣ a) :
      ∃ p ∈ tailPrimes n, p ∣ d ∧ p ∣ a := by
    obtain ⟨p,hp',hpd,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.pair d hd a ha)
    exact ⟨p,mem_erase.mpr ⟨fun e => h3 (e ▸ hpa),mem_erase.mpr ⟨fun e => h2 (e ▸ hpd),
      hp'.mem_primeFactors (hpd.trans (W.div d hd)) W.pos.ne'⟩⟩,hpd,hpa⟩
  have hn3 : ¬∀ a ∈ D, 3 ∣ a := fun h => hm ⟨3,Nat.prime_three,h⟩
  push Not at hn3
  obtain ⟨a,ha,h3⟩ := hn3
  obtain ⟨p,hp',hpd,_⟩ := find a ha h3
  have hn : ¬∀ b ∈ D, 3 ∣ b ∨ p ∣ b := fun h => hp ⟨p,hp',h⟩
  push Not at hn
  obtain ⟨b,hb,h3',hpb⟩ := hn
  obtain ⟨q,hq,hqd,hqb⟩ := find b hb h3'
  exact ⟨p,hp',q,hq,fun e => hpb (e.symm ▸ hqb),hpd,hqd⟩

theorem mixed (hm : ¬∃ p, Nat.Prime p ∧ ∀ d ∈ D, p ∣ d)
    (h6 : 6 ∉ D) (hs : 972/1001 ≤ sparseRate (tailPrimes n)) : cost n D ≤ rate n := by
  by_cases hp : ∃ p ∈ tailPrimes n, ∀ d ∈ D, 3 ∣ d ∨ p ∣ d
  · obtain ⟨p,hp,h⟩ := hp
    exact W.mixed_pair hm h6 hp h
  let E : Finset ℕ := {2,4,6,8,16,32,64}
  have se : ∀ e ∈ E, e ∣ 6^6 ∧ 2 ∣ e ∧ (e = 6 ∨ e ∣ 2^6) := by unfold E; decide
  have hmiss : ∀ e ∈ E, ∀ d ∈ D, ¬d ∣ e := by
    intro e h d hd hde
    rcases (se e h).2.2 with rfl | hu
    · exact W.miss_six h6 d hd hde
    exact W.no_power hm Nat.prime_two 6 d hd (hde.trans hu)
  have hb := cost_add W.pos W.div (fun e h => (se e h).1.trans W.pad) hmiss
  have hu : cost n (D ∪ E) ≤ 1 - sparseRate (tailPrimes n) / 2 := by
    apply odd_exclusion W.pos (dvd_trans (by decide) W.pad)
    intro d h
    rcases mem_union.mp h with hd | he
    · exact or_iff_not_imp_left.mpr (W.odd_double hm hp d hd)
    exact .inl (se d he).2.1
  norm_num [E,Finset.sum_insert] at hb hu
  linarith [W.low]

end HerzogSchonheim.Window
