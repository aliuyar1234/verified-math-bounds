module

public import HerzogSchonheim.DistantDescent
import all HerzogSchonheim.DistantDescent
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The pair of indices eight and fourteen with a fifth prime -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ}

theorem distant_eight (P : IsPartition H g) (ht : ∀ i, H i ≠ ⊤)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    (hn : 0 < n) (hp : 210^8 ∣ n) (hr : 113/500 ≤ rate n)
    {i j : ι} (hi : (H i).index = 8) (hj : (H j).index = 14) : DistantPrice n H := by
  have ha := eight_active hG hi
  have hh (k : ι) : 2 ∣ (H k).index := by
    by_cases h : i = k
    · rw [← h,hi];decide
    obtain ⟨p,hp,hpi,hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp (P.not_coprime h)
    rw [hi] at hpi
    have he := hp.dvd_of_dvd_pow (show p ∣ 2^3 from hpi)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp he) ▸ hpk
  have hd (j : ι) (h : ¬7 ∣ (H j).index) : 8 ∣ (H j).index := by
    by_cases he : i = j
    · rw [← he,hi]
    obtain ⟨a,ha',hd'⟩ := active_partner (by decide : Nat.Prime 7) ha (by omega) (by omega)
      (P.disjoint he) h
    rw [hi] at ha' hd'
    simpa [show a = 1 by simpa using ha'] using hd'
  have h14 (j : ι) (h : 7 ∣ (H j).index) : 14 ∣ (H j).index :=
    (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd (hh j) h

  have he : i ≠ j := by intro h;subst j;omega
  have hmark := Mark.of_disjoint hG hi hj (P.disjoint he)
  have hβ := mark_mass P hG hmark
  rw [hj] at hβ
  have hs := (theta_scheme hn ((by decide : 10 ∣ 210^8).trans hp)).1
  have hv : density (theta n) (indices H univ) id ≤ 5/28 := by
    have ht' : ∀ t ∈ [8,14], t ∣ 210^8 := by decide
    have hh : density (theta n) [8,14].toFinset id = 5/28 :=
      (theta_table hs _ (fun t h => (ht' _ h).trans hp) (by decide +kernel)).trans
        (by decide +kernel)
    rw [← hh]
    apply avg_mono
    intro x
    apply flag_mono
    rintro ⟨d,hD,hx⟩
    obtain ⟨k,_,rfl⟩ := mem_image.mp hD
    have hl := hG _ (ht k)
    by_cases h : 7 ∣ (H k).index
    · exact ⟨14,by decide,pass_dvd (by decide) (by omega) (h14 k h) x hx⟩
    exact ⟨8,by decide,pass_dvd (by decide) (by omega) (hd k h) x hx⟩
  let T := univ.filter fun k => Mark (H k)
  have hv' : density (theta n) (indices H T) id ≤ ((14:ℕ):ℚ)⁻¹ := by
    have hf := hs.2 _ ((by decide : 14 ∣ 210^8).trans hp)
    rw [← hf.2,← prob_pass hf.1]
    apply avg_mono
    intro x
    apply flag_mono
    rintro ⟨d,hD,hx⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hD
    exact pass_dvd (by decide) (by have := hG _ (ht k);omega)
      (h14 _ (mem_filter.mp hk).2.dvd) x hx
  unfold DistantPrice
  dsimp only
  unfold T at hv'
  norm_num at hβ hv'
  have hu := mul_le_mul hr hβ (by norm_num) (by linarith)
  linarith

end HerzogSchonheim.Exponents
