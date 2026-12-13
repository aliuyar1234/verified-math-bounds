module

public import HerzogSchonheim.KernelPrice
import all HerzogSchonheim.SparseCases
import all HerzogSchonheim.TailPrices
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The sharper three-quarter price away from seven -/

public section
namespace HerzogSchonheim
open Finset
variable {n : ℕ} {D : Finset ℕ}

theorem four_rates (W : TailData n 20) (hc : n.primeFactors.card ≤ 4) (h7 : ¬7 ∣ n) :
    8/33 ≤ rate n ∧ 54/55 ≤ sparseRate (tailPrimes n) := by
  have h2 := Nat.prime_two.mem_primeFactors (dvd_trans (by decide : 2 ∣ 30^8) W.pad) W.pos.ne'
  have h3 := Nat.prime_three.mem_primeFactors (dvd_trans (by decide : 3 ∣ 30^8) W.pad) W.pos.ne'
  have h3' : 3 ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,h3⟩
  have h5 : 5 ∈ tailPrimes n := mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,
    (by decide : Nat.Prime 5).mem_primeFactors (dvd_trans (by decide) W.pad) W.pos.ne'⟩⟩
  have hm : (tailPrimes n).card ≤ 2 := by
    unfold tailPrimes
    rw [card_erase_of_mem h3',card_erase_of_mem h2]
    omega
  have ht : Floor 11 1 (10/11) 1 := by
    apply floor_step (floor_zero 12) <;> first | decide | norm_num
  have he := ht ((tailPrimes n).erase 5) (by rw [card_erase_of_mem h5];omega) (by
    intro q hq
    obtain ⟨h5q,hq⟩ := mem_erase.mp hq
    obtain ⟨hp,hd,h2q,h3q⟩ := tail_mem hq
    have hs : ∀ i ∈ range 11, Nat.Prime i → i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 7 := by decide
    have h7q : q ≠ 7 := fun e => h7 (e ▸ hd)
    exact ⟨hp,by by_contra! h; have := hs q (mem_range.mpr h) hp;omega⟩)
  have hu := band_insert he (notMem_erase 5 _) (by decide : 1 ≤ 5) le_rfl (by norm_num) (by norm_num)
  rw [insert_erase h5] at hu
  obtain ⟨ha,hb⟩ := hu
  have hr : rate n = 1/3 * emptyRate (tailPrimes n) := by
    unfold rate tailPrimes emptyRate
    rw [← mul_prod_erase _ _ h2,← mul_prod_erase _ _ h3']
    push_cast
    ring
  push_cast at ha hb
  exact ⟨by linarith,by linarith⟩

private theorem four_cross (W : TailData n 20) (hr : 8/33 ≤ rate n) (h7 : ¬7 ∣ n)
    (hd : ∀ d ∈ D, d ∣ n) (hm : ∀ d ∈ D, 20 ≤ d)
    {q : ℕ} (hq : q ∈ tailPrimes n) (h : ∀ d ∈ D, 6 ∣ d ∨ q ∣ d) :
    cost n D ≤ 3/4 * rate n := by
  obtain ⟨hp,hqn,h2,h3⟩ := tail_mem hq
  have h6q : Nat.Coprime 6 q := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
    intro he
    rcases hp.dvd_mul.mp (show q ∣ 2*3 from he) with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  have hc := cost_two W.pos (h6q.mul_dvd_of_dvd_of_dvd (dvd_trans (by decide) W.pad) hqn)
  have hh (E : Finset ℕ) (he : ∀ e ∈ E, e ∣ 30^8 ∧ 0 < e ∧ e < 20 ∧ (6 ∣ e ∨ q ∣ e)) :
      cost n D + rate n * ∑ e ∈ E, (e:ℚ)⁻¹ ≤
        (6:ℚ)⁻¹ + (q:ℚ)⁻¹ - ((6:ℚ)*q)⁻¹ := by
    have hu := cost_add W.pos hd (E := E) (fun e h => (he e h).1.trans W.pad)
      (fun e h d hd' hde => (he e h).2.2.1.not_ge ((hm d hd').trans
        (Nat.le_of_dvd (he e h).2.1 hde)))
    exact hu.trans ((cost_cover n (E := {6,q}) (by
      intro d h'
      simpa using (mem_union.mp h').elim (h d) (fun ht => (he d ht).2.2.2))).trans hc)
  by_cases h5 : q = 5
  · subst q
    have hu := hh {5,6,10,12,15,18} (by decide)
    norm_num [Finset.sum_insert] at hu
    linarith
  have h11 : 11 ≤ q := by
    have hs : ∀ i ∈ range 11, Nat.Prime i → i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 7 := by decide
    have h7q : q ≠ 7 := fun e => h7 (e ▸ hqn)
    by_contra! h
    have := hs q (mem_range.mpr h) hp
    omega
  have hu := hh {6,12,18} (by
    have hh' : ∀ e ∈ ({6,12,18} : Finset ℕ), e ∣ 30^8 ∧ 0<e ∧ e<20 ∧ 6 ∣ e := by decide
    exact fun e h => ⟨(hh' e h).1,(hh' e h).2.1,(hh' e h).2.2.1,.inl (hh' e h).2.2.2⟩)
  norm_num [Finset.sum_insert,mul_inv_rev] at hu
  linarith [inv_anti₀ (by norm_num : (0:ℚ)<11) (show (11:ℚ) ≤ q by exact_mod_cast h11)]

theorem four_tail (W : TailData n 20) (h4 : n.primeFactors.card ≤ 4) (h7 : ¬7 ∣ n)
    (hd : ∀ d ∈ D, d ∣ n) (hm : ∀ d ∈ D, 20 ≤ d)
    (hc : ∀ d ∈ D, ∀ e ∈ D, ¬d.Coprime e) : cost n D ≤ 3/4 * rate n := by
  obtain ⟨hr,hs⟩ := four_rates W h4 h7
  by_cases h2 : ∀ d ∈ D, 2 ∣ d ∨ doubleTail n d
  · by_cases hev : ∀ d ∈ D, 2 ∣ d
    · let E : Finset ℕ := {2,4,6,8,10,12,16,18}
      have he : ∀ e ∈ E, e ∣ 30^8 ∧ 0 < e ∧ e < 20 ∧ 2 ∣ e := by unfold E;decide
      have hh := cost_add W.pos hd (E := E) (fun e h => (he e h).1.trans W.pad)
        (fun e h d hd' hde => (he e h).2.2.1.not_ge ((hm d hd').trans
          (Nat.le_of_dvd (he e h).2.1 hde)))
      have hu : cost n (D ∪ E) ≤ cost n {2} := cost_cover n fun d h =>
        ⟨2,mem_singleton_self _,(mem_union.mp h).elim (hev d) fun h => (he d h).2.2.2⟩
      rw [cost_one W.pos (dvd_trans (by decide) W.pad)] at hu
      norm_num [E,Finset.sum_insert] at hh hu
      linarith
    push Not at hev
    obtain ⟨s,hS,h2s⟩ := hev
    let E : Finset ℕ := {2,4,6,8,10,12,16,18,32}
    have he : ∀ e ∈ E, 20 ≤ e → e ∣ 2^6 := by unfold E;decide
    have hu := W.price hd hm (k := 2) (t := 1) (.inl rfl) (.inl rfl)
      (fun d hd => (h2 d hd).imp_right fun h => ⟨one_dvd _,h⟩) E W.pad (a := 20)
      le_rfl (by unfold E;decide) (fun e h hl d hd hde => hc d hd s hS
        (((Nat.prime_two.coprime_iff_not_dvd.mpr h2s).pow_left 6).coprime_dvd_left
        (hde.trans (he e h hl))))
    norm_num [E,Finset.sum_insert] at hu
    linarith
  by_cases h3 : ∀ d ∈ D, 3 ∣ d ∨ doubleTail n d
  · let E : Finset ℕ := {3,6,9,12,15,18}
    have he : ∀ e ∈ E, e < 20 := by unfold E;decide
    have hu := W.price hd hm (k := 3) (t := 1) (.inr rfl) (.inl rfl)
      (fun d hd => (h3 d hd).imp_right fun h => ⟨one_dvd _,h⟩) E W.pad (a := 20)
      le_rfl (by unfold E;decide) (fun e h hl => False.elim ((he e h).not_ge hl))
    norm_num [E,Finset.sum_insert] at hu
    linarith
  push Not at h2 h3
  obtain ⟨a,ha,ha2,hsa⟩ := h2
  obtain ⟨b,hb,hb3,hsb⟩ := h3
  have mem {p d : ℕ} (hp : p.Prime) (h : d ∈ D) (hpd : p ∣ d) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
      p ∈ tailPrimes n := mem_erase.mpr ⟨hp3,mem_erase.mpr ⟨hp2,
        hp.mem_primeFactors (hpd.trans (hd d h)) W.pos.ne'⟩⟩
  obtain ⟨q,hq,hqa,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hc a ha b hb)
  have ht := mem hq ha hqa (fun e => ha2 (e ▸ hqa)) (fun e => hb3 (e ▸ hqb))
  apply four_cross W hr h7 hd hm ht
  intro d h
  by_cases hq' : q ∣ d
  · exact .inr hq'
  left
  apply (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
  · obtain ⟨p,hp,hpb,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hc b hb d h)
    by_contra hn
    have hp' := mem hp hb hpb (fun e => hn (e ▸ hpd)) (fun e => hb3 (e ▸ hpb))
    exact hsb ⟨p,hp',q,ht,fun e => hq' (e ▸ hpd),hpb,hqb⟩
  · obtain ⟨p,hp,hpa,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hc a ha d h)
    by_contra hn
    have hp' := mem hp ha hpa (fun e => ha2 (e ▸ hpa)) (fun e => hn (e ▸ hpd))
    exact hsa ⟨p,hp',q,ht,fun e => hq' (e ▸ hpd),hpa,hqa⟩

end HerzogSchonheim
