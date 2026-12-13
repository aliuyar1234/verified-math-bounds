module

public import HerzogSchonheim.MiddlePacking

/-! # Which marks remain in the presence of twenty-eight -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle
open Finset Subgroup Table
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} {β : ℚ}

namespace Packing
variable (W : Packing n p U g β)
include W

omit [Fintype ι] in
theorem not_seventy {i j : ι} (hi : (U i).index = 28) (hn : ¬Mark (U i)) (hj : Mark (U j))
    (h70 : (U j).index = 70) : False := by
  have hdiv : (U j ⊔ (U i).normalCore).index ∣ 10 := by
    refine (hj.factor_or_divides (t := 10) h70).resolve_left ?_
    rintro ⟨V,hu,h7,h5⟩
    have hv : ¬7 ∣ (U i ⊔ V.normalCore).index :=
      fun h => hn (Mark.of_image W.low h7 h5 h)
    have htop : U i ⊔ V.normalCore = ⊤ := by
      by_contra hb
      have hh := index_dvd_of_le (le_sup_left : U i ≤ U i ⊔ V.normalCore)
      rw [hi] at hh
      exact (by decide : ∀ d ∈ Icc 7 28, d ∣ 28 → ¬7 ∣ d → False) _
        (mem_Icc.mpr ⟨W.low _ hb,Nat.le_of_dvd (by decide) hh⟩) hh hv
    exact no_seven_factor W.low W.noSeven (by rw [hi];decide) (by omega) h7 hu htop
  let B := U j ⊔ (U i).normalCore
  have hd := project_disjoint (W.disjoint (show i ≠ j by rintro rfl;contradiction))
  have hl := W.low B (by
    intro ht
    exact Set.disjoint_left.mp hd (mem_own U g i)
      (by change g i ∈ g j • (B : Set G);rw [ht,mem_leftCoset_iff];trivial))
  have hb : B.index = 10 := (by decide : ∀ d ∈ Icc 7 10, d ∣ 10 → d = 10)
    _ (mem_Icc.mpr ⟨hl,Nat.le_of_dvd (by decide) hdiv⟩) hdiv
  have h7 : 7 ∣ (U i).normalCore.index := (show 7 ∣ (U i).index by omega).trans
    (index_dvd_of_le (U i).normalCore_le)
  have := ten_partner hb (active_both W.low h7 (by omega) hd) hd.symm
  omega

omit [Fintype ι] in
theorem at_twenty_eight (hm : ∀ i, 21 ≤ (U i).index) {i : ι} (hi : (U i).index = 28)
    (hn : ¬Mark (U i)) (j : ι) (hj : Mark (U j)) : ByList [28,42,49,350] (U j).index := by
  obtain ⟨t,ht⟩ := hj.dvd
  have hh := W.pair j i t hj hn ht
  rw [hi] at hh
  have h7 : 14 ∣ (U j).index ∨ 49 ∣ (U j).index := by
    by_contra! h
    exact hh ((((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ t)).pow_left 2).mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (by omega : ¬7 ∣ t))).symm)
  rcases h7 with h|h
  · exact reach_sound (k := 4) (m := 21) (miss := [70]) (by decide : 0 < 14)
      (by decide +kernel) (W.factors j) (hm j) (by simpa only [List.mem_singleton] using show (U j).index ≠ 70 from W.not_seventy hi hn hj) h
  exact ⟨49,by simp,h⟩

omit [Fintype ι] in
theorem tail_missing (ha : ∀ i, 7 ∣ (U i).normalCore.index) :
    (∀ i, (U i).index ≠ 24) ∨ ∀ i, (U i).index ≠ 30 := by
  by_cases h : ∀ i, (U i).index ≠ 24
  · exact .inl h
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨C,hC,hc⟩ := twenty_four_quotient W.low (W.missing _ (by decide) (by decide))
    (W.missing _ (by decide) (by decide)) hi (ha i)
  exact .inr fun j hj => triples_thirty W.low hi hj hC hc
    (W.disjoint (by intro e;subst j;omega))

end Packing
end HerzogSchonheim.Exponents.Middle

