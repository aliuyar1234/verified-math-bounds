module

public import HerzogSchonheim.FreeRows
public import HerzogSchonheim.TwentyFour
public import HerzogSchonheim.SingleExtra
public import HerzogSchonheim.FamilyFourteen
public import HerzogSchonheim.FamilyTiny
public import HerzogSchonheim.FamilyTen

/-! # The short actions with order prime to seven -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

set_option maxHeartbeats 30000000

def Inactive (H : ι → Subgroup G) := ∃ i, (H i).index < 29 ∧ ¬7 ∣ (H i).normalCore.index

def Separated (H : ι → Subgroup G) :=
  (∀ i, (H i).index ≠ 16 ∧ (H i).index ≠ 20) ∧
  ((∀ i, (H i).index ≠ 24) ∨ ∀ i, (H i).index ≠ 30 ∧ (H i).index ≠ 50)

variable (W : Family n p H g)
include W

omit [Fintype ι] in
theorem alternatives (hsmall : (∀ i, 7 ∣ (H i).normalCore.index) →
    ∀ i, (H i).index ≠ 16 ∧ (H i).index ≠ 20) :
    Inactive H ∨ Separated H := by
  by_cases ha : ∃ i, (H i).index < 29 ∧ ¬7 ∣ (H i).normalCore.index
  · exact .inl ha
  right
  push Not at ha
  constructor
  · intro i
    by_cases h : (H i).index < 29
    · refine hsmall ?_ i
      intro j
      by_cases he : i = j
      · exact he ▸ ha i h
      exact active_both W.min (ha i h) (by omega) (W.part.disjoint he)
    omega
  by_cases h : ∀ i, (H i).index ≠ 24
  · exact .inl h
  push Not at h
  obtain ⟨i,hi⟩ := h
  right
  intro j
  by_cases he : i = j
  · subst j;omega
  have hd := W.part.disjoint he
  refine ⟨fun h30 => twenty_four_thirty W.min
    (fun h => W.absent 11 (by decide) (by decide) (by decide) (h.trans W.div))
    (fun h => W.absent 23 (by decide) (by decide) (by decide) (h.trans W.div))
    hi (ha i (by omega)) h30 hd,?_⟩
  have := twenty_four_partner W.min
    (fun h => W.absent 11 (by decide) (by decide) (by decide) (h.trans W.div))
    (fun h => W.absent 23 (by decide) (by decide) (by decide) (h.trans W.div))
    hi (ha i (by omega)) hd
  omega

omit [Finite G] in
theorem small_mark {R S L : List ℕ} {m : ℕ} {c : ℚ} (hl : LiftRow R [] L m)
    (hD : density (theta n) (indices H univ) id ≤ c)
    (hc : c + 59/50 * upper L R + (17/5600+3/10000) ≤
      24/145 * (1+59/50*(7*(m:ℚ)⁻¹)))
    (hs : ∀ i t, (H i).index = 7*t → ByList S t)
    (hu : ∀ t, ByList S t → ByList R (7*t))
    (hm : ∀ i t, (H i).index = 7*t → m ≤ (H i).index)
    (hb : 7*(m:ℚ)⁻¹ ≤ mass H (marked H)) : Price29 n H := by
  apply W.toFifth.close hD _ hb (beta H) hc
  refine (W.toFifth.lift_two (D := ∅) hl (by simp) ?_).2
  intro d hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  obtain ⟨t,ht⟩ := (mem_filter.mp hj).2.dvd
  exact ⟨W.order _,ht ▸ hu t (hs j t ht),hm j t ht⟩

theorem freeEven (hm : ∀ i, 15 ≤ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (ha : Inactive H)
    (hr : ∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → ByList [2] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [2] t) : Price29 n H := by
  have hh (i : ι) (t : ℕ) (ht : (H i).index = 7*t) : ByList [10, 16, 24, 36, 54] t := by
    have hu := W.inactive_image ha i
    have hv := hs i t ht
    simp [ByList,or_and_right,exists_or] at hu hv ⊢
    omega
  have he : Extra p H [10, 15, 16, 24, 25, 27, 36] := fun i _ => W.inactive_image ha i
  refine W.charged absEven_charge ?_ (fun i _ => hh i)
  exact (W.band row_freeEven (by decide +kernel) he hm (fun i => by simp [h18 i])
    ⟨hr,fun i _ => hh i⟩).trans (by decide +kernel)

theorem freeMixed (hm : ∀ i, 15 ≤ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (ha : Inactive H)
    (hr : ∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → ByList [6, 10] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [2, 15] t) : Price29 n H := by
  have hh (i : ι) (t : ℕ) (ht : (H i).index = 7*t) : ByList [10, 15, 16, 24, 36, 54] t := by
    have hu := W.inactive_image ha i
    have hv := hs i t ht
    simp [ByList,or_and_right,exists_or] at hu hv ⊢
    omega
  have he : Extra p H [10, 15, 16, 24, 25, 27, 36] := fun i _ => W.inactive_image ha i
  refine W.charged absMixed_charge ?_ (fun i _ => hh i)
  exact (W.band row_freeMixed (by decide +kernel) he hm (fun i => by simp [h18 i])
    ⟨hr,fun i _ => hh i⟩).trans (by decide +kernel)

theorem freeSingle (hm : ∀ i, 15 ≤ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (ha : Inactive H)
    (hr : ∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → ByList [6] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [2, 3] t) : Price29 n H := by
  have hh (i : ι) (t : ℕ) (ht : (H i).index = 7*t) : ByList [10, 15, 16, 24, 27, 36] t := by
    have hu := W.inactive_image ha i
    have hv := hs i t ht
    simp [ByList,or_and_right,exists_or] at hu hv ⊢
    omega
  have he : Extra p H [10, 15, 16, 24, 25, 27, 36] := fun i _ => W.inactive_image ha i
  refine W.charged absSingle_charge ?_ (fun i _ => hh i)
  exact (W.band row_freeSingle (by decide +kernel) he hm (fun i => by simp [h18 i])
    ⟨hr,fun i _ => hh i⟩).trans (by decide +kernel)

theorem freeThree (hm : ∀ i, 15 ≤ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (ha : Inactive H)
    (hr : ∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → ByList [3] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [3] t) : Price29 n H := by
  have hh (i : ι) (t : ℕ) (ht : (H i).index = 7*t) : ByList [15, 24, 27, 30, 36] t := by
    have hu := W.inactive_image ha i
    have hv := hs i t ht
    simp [ByList,or_and_right,exists_or] at hu hv ⊢
    omega
  have he : Extra p H [10, 15, 16, 24, 25, 27, 36] := fun i _ => W.inactive_image ha i
  refine W.charged absThree_charge ?_ (fun i _ => hh i)
  exact (W.band row_freeThree (by decide +kernel) he hm (fun i => by simp [h18 i])
    ⟨hr,fun i _ => hh i⟩).trans (by decide +kernel)

theorem freeDouble (hm : ∀ i, 15 ≤ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (ha : Inactive H)
    (hr : ∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → ByList [6, 15] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [3, 10] t) : Price29 n H := by
  have hh (i : ι) (t : ℕ) (ht : (H i).index = 7*t) : ByList [10, 15, 24, 27, 36] t := by
    have hu := W.inactive_image ha i
    have hv := hs i t ht
    simp [ByList,or_and_right,exists_or] at hu hv ⊢
    omega
  have he : Extra p H [10, 15, 16, 24, 25, 27, 36] := fun i _ => W.inactive_image ha i
  refine W.charged absDouble_charge ?_ (fun i _ => hh i)
  exact (W.band row_freeDouble (by decide +kernel) he hm (fun i => by simp [h18 i])
    ⟨hr,fun i _ => hh i⟩).trans (by decide +kernel)

theorem freeTriple (hm : ∀ i, 15 ≤ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (ha : Inactive H)
    (hr : ∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → ByList [6, 10, 15] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [6, 10, 15] t) : Price29 n H := by
  have hh (i : ι) (t : ℕ) (ht : (H i).index = 7*t) : ByList [10, 15, 24, 36, 54] t := by
    have hu := W.inactive_image ha i
    have hv := hs i t ht
    simp [ByList,or_and_right,exists_or] at hu hv ⊢
    omega
  have he : Extra p H [10, 15, 16, 24, 25, 27, 36] := fun i _ => W.inactive_image ha i
  refine W.charged absTriple_charge ?_ (fun i _ => hh i)
  exact (W.band row_freeTriple (by decide +kernel) he hm (fun i => by simp [h18 i])
    ⟨hr,fun i _ => hh i⟩).trans (by decide +kernel)

end HerzogSchonheim.Exponents.Family
