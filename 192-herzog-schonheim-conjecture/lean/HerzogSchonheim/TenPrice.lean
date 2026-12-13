module

public import HerzogSchonheim.NearPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The unmodified three-quarter bound at degree ten, away from seven -/

public section
namespace HerzogSchonheim
open Finset
variable {n : ℕ} {D : Finset ℕ}

private theorem omit_atoms (hn : 0 < n) (hd : ∀ d ∈ D, d ∣ n) {a : ℕ} (ha : a ∣ n)
    (hall : ∀ d ∈ D, a ∣ d) (E : Finset ℕ) (he : ∀ e ∈ E, e ∣ n ∧ a ∣ e)
    (hm : ∀ e ∈ E, ∀ d ∈ D, ¬d ∣ e) :
    cost n D + rate n * ∑ e ∈ E, (e:ℚ)⁻¹ ≤ (a:ℚ)⁻¹ := by
  refine (cost_add hn hd (fun e h => (he e h).1) hm).trans ?_
  rw [← cost_one hn ha]
  exact cost_cover n fun d h => ⟨a,mem_singleton_self _,(mem_union.mp h).elim
    (hall d) (fun h => (he d h).2)⟩

private theorem sixteen_price (hn : 0 < n) (h30 : 30^8 ∣ n) (hd : ∀ d ∈ D, d ∣ n)
    (hall : ∀ d ∈ D, 16 ∣ d) (hm : ∀ d ∈ D, ¬d ∣ 1280) (hr : 8/33 ≤ rate n) :
    cost n D ≤ 1/36 := by
  let E : Finset ℕ := {16,32,64,128,256,80,160,320,640,1280}
  have hh : ∀ e ∈ E, e ∣ 1280 ∧ 16 ∣ e := by decide
  have ha := omit_atoms hn hd ((by decide : 16 ∣ 30^8).trans h30) hall E
    (fun e h => ⟨(hh e h).1.trans ((by decide : 1280 ∣ 30^8).trans h30),(hh e h).2⟩)
    (fun e h d he hd => hm d he (hd.trans (hh e h).1))
  norm_num [E,sum_insert] at ha
  linarith

theorem ten_price (hn : 0 < n) (h30 : 30^8 ∣ n) (hr : 8/33 ≤ rate n)
    (hd : ∀ d ∈ D, d ∣ n) (hm : ∀ d ∈ D, 7 ≤ d)
    (hpair : ∀ d ∈ D, ∀ e ∈ D, ¬d.Coprime e)
    {b : ℕ} (hb : b = 16 ∨ 36 ≤ b) (hb' : b ∣ n)
    (hdiv : ∀ d ∈ D, ¬5 ∣ d → b ∣ d) : cost n D ≤ 3/4 * rate n := by
  by_cases h : ∀ e ∈ D, 2 ∣ e
  · have he := cost_bound_sum (D := D) (E := {10,b}) hn hd (by
      intro d hD
      by_cases h5 : 5 ∣ d
      · exact ⟨10,by simp,(by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd (h _ hD) h5⟩
      exact ⟨b,by simp,hdiv _ hD h5⟩)
    rw [sum_insert (by simp;omega),sum_singleton] at he
    have hu := inv_anti₀ (by norm_num : (0:ℚ)<16) (show (16:ℚ) ≤ b by
      exact_mod_cast (show 16 ≤ b by omega))
    norm_num at he hu
    linarith
  push Not at h
  obtain ⟨e,he,he'⟩ := h
  let T := D.filter (fun d => 5 ∣ d)
  let U := D.filter (fun d => ¬5 ∣ d)
  have hc : cost n D ≤ cost n T + cost n U := by
    refine le_trans (cost_mono n ?_) (cost_union n T U)
    intro d hD
    simp [T,U,hD,em]
  have h5n := (by decide : 5 ∣ 30^8).trans h30
  have ht := omit_atoms (D := T) hn (fun d h => hd d (mem_filter.mp h).1)
    h5n (fun _ h => (mem_filter.mp h).2) {5} (by simp [h5n]) (by
      intro i hi d h hv
      rw [mem_singleton.mp hi] at hv
      have := Nat.le_of_dvd (by decide) hv
      have := hm d (mem_filter.mp h).1
      omega)
  norm_num at ht
  have hu : cost n U ≤ 1/36 := by
    have hh (d : ℕ) (h : d ∈ U) := hdiv d (mem_filter.mp h).1 (mem_filter.mp h).2
    rcases hb with rfl | hb
    · refine sixteen_price hn h30 (fun d h => hd _ (mem_filter.mp h).1) hh ?_ hr
      intro d h hd'
      have h5 : ¬5 ∣ d := (mem_filter.mp h).2
      have hcop := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm
      have hdd : d ∣ 2^8 := hcop.dvd_of_dvd_mul_left hd'
      exact hpair e he d (mem_filter.mp h).1
        (((Nat.prime_two.coprime_iff_not_dvd.mpr he').symm.pow_right 8).coprime_dvd_right hdd)
    have hU : cost n U ≤ cost n {b} :=
      cost_cover n fun d h => ⟨b,mem_singleton_self _,hh _ h⟩
    rw [cost_one hn hb'] at hU
    exact hU.trans (by rw [one_div];exact inv_anti₀ (by norm_num) (by exact_mod_cast hb))
  linarith

end HerzogSchonheim
