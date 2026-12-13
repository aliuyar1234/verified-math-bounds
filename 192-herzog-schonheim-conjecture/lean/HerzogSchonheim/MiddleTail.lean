module

public import HerzogSchonheim.MiddleOmissions
public import HerzogSchonheim.MiddleAbs24
public import HerzogSchonheim.MiddleAbs30
public import HerzogSchonheim.MiddleMark24
public import HerzogSchonheim.MiddleMark30
public import HerzogSchonheim.MiddleUn24
public import HerzogSchonheim.MiddleUn30

/-! # Packing estimates when every index is at least twenty-one -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle
open Finset Subgroup Table
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} {β : ℚ}

namespace Packing
variable (W : Packing n p U g β)
include W

theorem tail (hm : ∀ i, 21 ≤ (U i).index) (ha : ∀ i, 7 ∣ (U i).normalCore.index) :
    Price n U β := by
  have step {k : ℕ} (hk : ∀ i, (U i).index ≠ k) {L A B : List ℕ}
      {ta tb tc td : Tree} (h1 : ta.check [7] 0 A = true) (h2 : tb.check [7] (1/3) L = true)
      (h3 : tc.check [7] (1/4) B = true) (h4 : td.check [28,42,49,350] 0 L = true)
      (ht : reach A [k,28] [2,3,5,7] 21 9 1 = true ∧ reach L [k] [2,3,5,7] 21 9 1 = true ∧
        reach B [k,21] [2,3,5,7] 21 9 1 = true) : Price n U β := by
    have hh (i : ι) := reach_sound (by decide : 0 < 1) ht.2.1 (W.factors i) (hm i)
      (by simp [hk i]) (one_dvd _)
    have h7 (i : ι) (h : Mark (U i)) : ByList [7] (U i).index := ⟨7,by simp,h.dvd⟩
    by_cases h : ∀ i, (U i).index ≠ 28
    · exact W.basic h1 (fun i => reach_sound (by decide : 0 < 1) ht.1 (W.factors i) (hm i)
        (by simp [hk i,h i]) (one_dvd _))
    push Not at h
    obtain ⟨i,hi⟩ := h
    by_cases hmi : Mark (U i)
    swap
    · exact W.pay h4 W.nonneg hh (W.at_twenty_eight hm hi hmi)
    by_cases h21 : ∀ j, (U j).index ≠ 21
    · have hβ := W.witness i hmi
      rw [hi] at hβ
      exact W.pay h3 (by norm_num at hβ;exact hβ)
        (fun j => reach_sound (by decide : 0 < 1) ht.2.2 (W.factors j) (hm j)
          (by simp [hk j,h21 j]) (one_dvd _)) h7
    push Not at h21
    obtain ⟨j,hj⟩ := h21
    have hmj : Mark (U j) := by
      by_contra hn
      have hh := W.pair i j 4 hmi hn hi
      rw [hj] at hh
      contradiction
    have hβ := W.witness j hmj
    rw [hj] at hβ
    exact W.pay h2 (by norm_num at hβ;exact hβ) hh h7
  rcases W.tail_missing ha with h|h
  · exact step h exact_abs24 exact_both24 exact_mark24 exact_un24 (by decide +kernel)
  exact step h exact_abs30 exact_both30 exact_mark30 exact_un30 (by decide +kernel)

end Packing
end HerzogSchonheim.Exponents.Middle
