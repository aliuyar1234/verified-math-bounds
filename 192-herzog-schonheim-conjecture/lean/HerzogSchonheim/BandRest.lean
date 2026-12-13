module

public import HerzogSchonheim.BandPairs
public import HerzogSchonheim.SingleBand
public import HerzogSchonheim.OtherRows

/-! # Other common divisors and mixed supports -/

public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

set_option maxHeartbeats 30000000

variable (W : Family n p H g)
include W

theorem three (hm : ∀ i, 15 ≤ (H i).index) (he : Extra p H [7,8,9,10,12,15,25])
    (h3 : ∀ i, 3 ∣ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (h15 : (∀ i, (H i).index ≠ 15) ∨ Inactive H) : Price29 n H := by
  have hr (i : ι) (_ : ¬p ∣ (H i).index) (_ : ¬7 ∣ (H i).index) : ByList [3] (H i).index :=
    ⟨3,by simp,h3 i⟩
  have hs (i : ι) (t : ℕ) (h : (H i).index = 7*t) : ByList [3] t :=
    ⟨3,by simp,by have := h3 i;omega⟩
  rcases h15 with h | h
  · refine W.charged allThree_charge ?_ (fun i _ => hs i)
    exact (W.band row_n15 (by decide +kernel) he hm (fun i => by simp [h i,h18 i])
      ⟨hr,fun i _ => hs i⟩).trans (by decide +kernel)
  exact W.freeThree hm h18 h hr hs

theorem double_tail (hm : ∀ i, 15 ≤ (H i).index) (he : Extra p H [7,8,9,10,12,15,25])
    (h18 : ∀ i, (H i).index ≠ 18)
    (h15 : (∀ i, (H i).index ≠ 15) ∨ Inactive H)
    (hsmall : (∀ i, 7 ∣ (H i).normalCore.index) → ∀ i, (H i).index ≠ 16 ∧ (H i).index ≠ 20)
    (hr : ∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → ByList [6,15] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [3,10] t) : Price29 n H := by
  rcases h15 with h | h
  swap
  · exact W.freeDouble hm h18 h hr hs
  rcases W.alternatives hsmall with ha | ⟨_,hal⟩
  · exact W.freeDouble hm h18 ha hr hs
  refine W.charged dbl_charge ?_ (fun i _ => hs i)
  rcases hal with h24 | h30
  · exact (W.band row_n24 (by decide +kernel) he hm (fun i => by simp [h i,h18 i,h24 i])
      ⟨hr,fun i _ => hs i⟩).trans (by decide +kernel)
  exact (W.band row_n30 (by decide +kernel) he hm (fun i => by simp [h i,h18 i,(h30 i).1])
    ⟨hr,fun i _ => hs i⟩).trans (by decide +kernel)

theorem triple_tail (hm : ∀ i, 15 ≤ (H i).index) (he : Extra p H [7,8,9,10,12,15,25])
    (h18 : ∀ i, (H i).index ≠ 18)
    (h15 : (∀ i, (H i).index ≠ 15) ∨ ∃ i, (H i).index < 29 ∧ ¬7 ∣ (H i).normalCore.index)
    (hr : ∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → ByList [6,10,15] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [6,10,15] t) : Price29 n H := by
  rcases h15 with hn | h
  · refine W.charged triple_charge ?_ (fun i _ => hs i)
    exact (W.band row_mix15 (by decide +kernel) he hm (fun i => by simp [hn i,h18 i])
      ⟨hr,fun i _ => hs i⟩).trans (by decide +kernel)
  exact W.freeTriple hm h18 h hr hs

end HerzogSchonheim.Exponents.Family
