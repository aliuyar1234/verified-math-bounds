module

public import HerzogSchonheim.FreeBands
public import HerzogSchonheim.EvenRows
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

theorem marked_28 {i : ι} (hi : (H i).index = 28) (hm : Mark (H i))
    (hl : ∀ i, 15 ≤ (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [2,15] t)
    (hd : density (theta n) (indices H univ) id ≤ 144/1000) : Price29 n H := by
  refine W.small_mark (R := [14,105]) (L := [28,42,98]) (m := 28) (by decide +kernel)
    hd (by decide +kernel) hs ?_ ?_ (by rw [← hi];exact W.witness hm)
  · intro t h
    simp [ByList,or_and_right,exists_or] at h ⊢
    omega
  intro i t ht
  have hh := hs i t ht
  simp [ByList,or_and_right,exists_or] at hh
  have := hl i
  omega

theorem even (hN : ∀ V : Subgroup G, V.index = 7 → ¬V.Normal)
    (hm : ∀ i, 15 ≤ (H i).index) {i : ι} (hi : ¬p ∣ (H i).normalCore.index)
    (h2 : ∀ i, 2 ∣ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (hsmall : (∀ i, 7 ∣ (H i).normalCore.index) → ∀ i, (H i).index ≠ 16 ∧ (H i).index ≠ 20) :
    Price29 n H := by
  have hr (i : ι) (_ : ¬p ∣ (H i).index) (_ : ¬7 ∣ (H i).index) :
      ByList [2] (H i).index := ⟨2,by simp,h2 i⟩
  have hs (i : ι) (t : ℕ) (h : (H i).index = 7*t) : ByList [2] t := by
    have := h2 i
    exact ⟨2,by simp,by omega⟩
  have he := W.even_extra hi h2
  have ha := hr
  rcases W.alternatives hsmall with h | ⟨hh,h24 | h30⟩
  · exact W.freeEven hm h18 h ha hs
  swap
  · refine W.omission ?_ (fun i _ => hs i)
    exact (W.band row_no30Even (by decide +kernel) he hm
      (fun i => by simp [h18 i,(hh i).1,(hh i).2,(h30 i).1,(h30 i).2])
      ⟨ha,fun i _ => hs i⟩).trans (by decide +kernel)
  by_cases hn : ∀ i, (H i).index ≠ 28
  · refine W.omission ?_ (fun i _ => hs i)
    exact (W.band row_no24Even (by decide +kernel) he hm
      (fun i => by simp [h18 i,(hh i).1,(hh i).2,h24 i,hn i])
      ⟨ha,fun i _ => hs i⟩).trans (by decide +kernel)
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  have hd := W.band row_yes28Even (by decide +kernel) he hm
    (fun i => by simp [h18 i,(hh i).1,(hh i).2,h24 i]) ⟨ha,fun i _ => hs i⟩
  by_cases hmk : Mark (H k)
  · refine W.marked_28 hk hmk hm ?_ (hd.trans (by decide +kernel))
    intro j t ht
    have := h2 j
    exact ⟨2,by simp,by omega⟩
  have ex : Extra p H [8,14,20,30,36,50,54] := by
    intro j hj
    exact W.divisor_28 hk (different (W.small_core (i := k) (by omega)) hj)
      (index_dvd_of_le le_sup_left) (h2 j)
  refine W.mark_even ?_ ?_
  · exact (W.band row_p28Even (by decide +kernel) ex hm
      (fun i => by simp [h18 i,(hh i).1,(hh i).2,h24 i]) ⟨ha,fun i _ => hs i⟩).trans
      (by decide +kernel)
  intro j hj t ht
  rcases W.mark_28 hN hk hmk hj ht with h | h
  · exact h
  have := h2 j
  exact ⟨14,by simp,by omega⟩

theorem mixed (hN : ∀ V : Subgroup G, V.index = 7 → ¬V.Normal)
    (hm : ∀ i, 15 ≤ (H i).index) (he : Extra p H [7,8,9,10,12,15,25])
    (h18 : ∀ i, (H i).index ≠ 18)
    (hsmall : (∀ i, 7 ∣ (H i).normalCore.index) → ∀ i, (H i).index ≠ 16 ∧ (H i).index ≠ 20)
    (hr : ∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → ByList [6,10] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [2,15] t) : Price29 n H := by
  have ha := hr
  rcases W.alternatives hsmall with h | ⟨hh,h24 | h30⟩
  · exact W.freeMixed hm h18 h ha hs
  swap
  · refine W.mixture ?_ (fun i _ => hs i)
    exact (W.band row_no30Mixed (by decide +kernel) he hm
      (fun i => by simp [h18 i,(hh i).2,(h30 i).1,(h30 i).2])
      ⟨ha,fun i _ => hs i⟩).trans (by decide +kernel)
  by_cases hn : ∀ i, (H i).index ≠ 28
  · refine W.mixture ?_ (fun i _ => hs i)
    exact (W.band row_no24Mixed (by decide +kernel) he hm
      (fun i => by simp [h18 i,(hh i).2,h24 i,hn i])
      ⟨ha,fun i _ => hs i⟩).trans (by decide +kernel)
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  have hd := W.band row_yes28Mixed (by decide +kernel) he hm
    (fun i => by simp [h18 i,(hh i).2,h24 i]) ⟨ha,fun i _ => hs i⟩
  by_cases hmk : Mark (H k)
  · exact W.marked_28 hk hmk hm hs (hd.trans (by decide +kernel))
  refine W.charged mark_mixed_charge (hd.trans (by decide +kernel)) ?_
  intro j hj t ht
  have hu := W.mark_28 hN hk hmk hj ht
  have hv := hs j t ht
  simp [ByList,or_and_right,exists_or] at hu hv ⊢
  omega

end HerzogSchonheim.Exponents.Family
