module

public import HerzogSchonheim.FreeBands
public import HerzogSchonheim.SingleRows
public import HerzogSchonheim.TwentyFour
public import HerzogSchonheim.SingleExtra
public import HerzogSchonheim.FamilyFourteen
public import HerzogSchonheim.FamilyTiny
public import HerzogSchonheim.FamilyTen

/-! # The short actions left in the tail -/

public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

set_option maxHeartbeats 30000000

variable (W : Family n p H g)
include W

theorem single (hm : ∀ i, 15 ≤ (H i).index) (he : Extra p H [7,8,9,10,12,15,25])
    (h18 : ∀ i, (H i).index ≠ 18)
    (hsmall : (∀ i, 7 ∣ (H i).normalCore.index) → ∀ i, (H i).index ≠ 16 ∧ (H i).index ≠ 20)
    (hr : ∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → ByList [6] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [2,3] t) : Price29 n H := by
  have h : Restrict p H [6] [2,3] := ⟨hr,fun k _ => hs k⟩
  rcases W.alternatives hsmall with ha | ⟨_,hal⟩
  · exact W.freeSingle hm h18 ha hr hs
  by_cases h21 : ∀ i, (H i).index ≠ 21
  · by_cases h28 : ∀ i, (H i).index ≠ 28
    · refine W.pair_fee ?_ (fun i _ => hs i)
      rcases hal with h24 | h30
      · exact (W.band row_sneither24 (by decide +kernel) he hm
          (fun i => by simp [h18 i,h24 i,h21 i,h28 i]) h).trans (by decide +kernel)
      exact (W.band row_sneither30 (by decide +kernel) he hm
          (fun i => by simp [h18 i,(h30 i).1,h21 i,h28 i]) h).trans (by decide +kernel)
    push Not at h28
    obtain ⟨k,hk⟩ := h28
    have hh : density (theta n) (indices H univ) id ≤ 12901/100000 := by
      rcases hal with h24 | h30
      · exact (W.band row_s2824 (by decide +kernel) he hm
          (fun i => by simp [h18 i,h24 i,h21 i]) h).trans (by decide +kernel)
      exact (W.band row_s2830 (by decide +kernel) he hm
          (fun i => by simp [h18 i,(h30 i).1,h21 i]) h).trans (by decide +kernel)
    by_cases hmk : Mark (H k)
    · refine W.small_mark (R := [14,21]) (L := [28,42,63,98,147]) (m := 28)
        (by decide +kernel) hh (by decide +kernel) hs ?_ ?_ (by rw [← hk];exact W.witness hmk)
      · intro t h
        simp [ByList,or_and_right,exists_or] at h ⊢
        omega
      intro i t ht
      have := hm i
      have := h21 i
      omega
    refine W.charged u28_charge hh ?_
    intro j hj t ht
    have hn := W.part.marked_pair W.min hj hmk ht
    rw [hk] at hn
    have h2 : 2 ∣ t ∨ 7 ∣ t := by
      by_contra! h
      exact hn ((((Nat.prime_two.coprime_iff_not_dvd.mpr h.1).pow_left 2).mul_left
        ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h.2)).symm)
    have := hs j t ht
    simp [ByList,or_and_right,exists_or] at this ⊢
    omega
  push Not at h21
  obtain ⟨i,hi⟩ := h21
  have hh : density (theta n) (indices H univ) id ≤ 1703/12500 := by
    by_cases h28 : ∀ i, (H i).index ≠ 28
    · rcases hal with h24 | h30
      · exact (W.band row_s2124 (by decide +kernel) he hm
          (fun i => by simp [h18 i,h24 i,h28 i]) h).trans (by decide +kernel)
      exact (W.band row_s2130 (by decide +kernel) he hm
          (fun i => by simp [h18 i,(h30 i).1,h28 i]) h).trans (by decide +kernel)
    push Not at h28
    obtain ⟨j,hj⟩ := h28
    have hu := W.single_extra hi hj (by
      rintro k ⟨t,ht⟩
      have := hs k t ht
      simp [ByList,or_and_right,exists_or] at this ⊢
      omega)
    rcases hal with h24 | h30
    · exact (W.band row_sboth24 (by decide +kernel) hu hm
        (fun i => by simp [h18 i,h24 i]) h).trans (by decide +kernel)
    exact (W.band row_sboth30 (by decide +kernel) hu hm
        (fun i => by simp [h18 i,(h30 i).1]) h).trans (by decide +kernel)
  by_cases hmi : Mark (H i)
  · refine W.small_mark (R := [14,21]) (L := [21,28,98]) (m := 21)
      (by decide +kernel) hh (by decide +kernel) hs ?_ ?_ (by rw [← hi];exact W.witness hmi)
    · intro t h
      simp [ByList,or_and_right,exists_or] at h ⊢
      omega
    intro i t ht
    have := hm i
    omega
  refine W.charged u21_charge hh ?_
  intro j hj t ht
  have hn := W.part.marked_pair W.min hj hmi ht
  rw [hi] at hn
  have hu := hs j t ht
  have he : 3 ∣ t ∨ 7 ∣ t := by
    by_contra! h
    exact hn (((Nat.prime_three.coprime_iff_not_dvd.mpr h.1).mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h.2)).symm)
  simp [ByList,or_and_right,exists_or] at hu ⊢
  omega

end HerzogSchonheim.Exponents.Family
