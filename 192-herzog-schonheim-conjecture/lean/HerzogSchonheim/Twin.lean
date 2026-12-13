module

public import HerzogSchonheim.TwoLayers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The two larger primes when seven is absent -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical

structure Twin (n a b : ℕ) (D : Finset ℕ) : Prop where
  pos : 0 < n
  pa : a.Prime
  pb : b.Prime
  lo : 11 ≤ a
  lt : a < b
  A : 30^8*a^2 ∣ n
  B : 30^8*b ∣ n
  supp : n.primeFactors = {2,3,5,a,b}
  div : ∀ d ∈ D, d ∣ n
  pair : ∀ d ∈ D, ∀ e ∈ D, ¬d.Coprime e

namespace Twin
variable {n a b d : ℕ} {D : Finset ℕ} (W : Twin n a b D)
include W

theorem pad : 30^8 ∣ n := (dvd_mul_right _ _).trans W.A

theorem bounds : 13 ≤ b ∧ (a = 11 ∨ 13 ≤ a ∧ 17 ≤ b) := by
  have ht : ∀ p ∈ Ico 11 17, Nat.Prime p → p = 11 ∨ p = 13 := by decide
  have := W.lo
  have := W.lt
  have ha : a = 11 ∨ a = 13 ∨ 17 ≤ a := by
    by_cases h : a < 17
    · exact (ht _ (mem_Ico.mpr ⟨W.lo,h⟩) W.pa).imp_right .inl
    omega
  have hb : b = 11 ∨ b = 13 ∨ 17 ≤ b := by
    by_cases h : b < 17
    · exact (ht _ (mem_Ico.mpr ⟨by omega,h⟩) W.pb).imp_right .inl
    omega
  omega

theorem invs : (a:ℚ)⁻¹ ≤ 1/11 ∧ (b:ℚ)⁻¹ ≤ 1/13 := by
  rw [one_div,one_div]
  exact ⟨inv_anti₀ (by norm_num) (by exact_mod_cast W.lo),
    inv_anti₀ (by norm_num) (by exact_mod_cast W.bounds.1)⟩

theorem rate_bound : 24/143 ≤ 3/4 * rate n := by
  have := W.lo
  have := W.lt
  have hh : rate n = 4/15 * ((1-(a:ℚ)⁻¹)*(1-(b:ℚ)⁻¹)) := by
    rw [rate,W.supp]
    norm_num [show 2 ≠ a by omega,show 3 ≠ a by omega,show 5 ≠ a by omega,
      show 2 ≠ b by omega,show 3 ≠ b by omega,show 5 ≠ b by omega,show a ≠ b by omega]
    ring
  obtain ⟨ha,hb⟩ := W.invs
  rw [hh]
  linarith [mul_le_mul (sub_le_sub_left ha 1) (sub_le_sub_left hb 1)
    (by norm_num) (by linarith)]

theorem primes {q : ℕ} (hp : q.Prime) (hq : q ∣ n) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = a ∨ q = b := by
  have := hp.mem_primeFactors hq W.pos.ne'
  rwa [W.supp,mem_insert,mem_insert,mem_insert,mem_insert,mem_singleton] at this

theorem no_seven : ¬7 ∣ n := by
  intro h
  have := W.primes (by decide) h
  have := W.lo
  have := W.lt
  omega

theorem smooth (hd : d ∣ n) (ha : ¬a ∣ d) (hb : ¬b ∣ d) : Smooth235 d := by
  intro q hq h
  have ht := W.primes hq (h.trans hd)
  have he : q ≠ a := fun e => ha (e ▸ h)
  have hf : q ≠ b := fun e => hb (e ▸ h)
  omega

theorem positive (hd : d ∈ D) : 0 < d := Nat.pos_of_dvd_of_pos (W.div d hd) W.pos

theorem theta_ordinary : density (theta n) D id ≤ cost n D := by
  have hh := theta_le_cost (d := id) (S := D) W.pos ((by decide : 10 ∣ 30^8).trans W.pad) W.div
  rwa [image_id] at hh

omit W in
theorem coprime {p t : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (h : t ∣ 30^8) : t.Coprime p := by
  apply Nat.Coprime.coprime_dvd_left h
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
  intro hh
  have := hp.dvd_factorial.mp (hh.trans (by decide : 30 ∣ Nat.factorial 5))
  omega

theorem empty_low (h : ∀ d ∈ D, ¬Smooth235 d) : density (theta n) D id ≤ 24/143 := by
  have hh := cost_bound_sum (D := D) (E := {a,b}) W.pos W.div (by
    intro d hd
    by_cases ha : a ∣ d
    · exact ⟨a,by simp,ha⟩
    exact ⟨b,by simp,by_contradiction fun hb => h d hd (W.smooth (W.div d hd) ha hb)⟩)
  rw [sum_insert (by simp [W.lt.ne]),sum_singleton] at hh
  exact W.theta_ordinary.trans (hh.trans (by linarith [W.invs.1,W.invs.2]))

end Twin
end HerzogSchonheim.Exponents
