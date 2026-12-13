module

public import HerzogSchonheim.PlainPrice
import all HerzogSchonheim.PlainPrice
public import HerzogSchonheim.MarkProjection
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Separate prices for the actions on eight, nine and ten letters -/

public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} {p : ℕ} (W : Family n p H g)
include W

theorem seven {i : ι} (hi : (H i).index = 7) : Price29 n H := by
  have hh := W.power (by decide : Nat.Prime 7) (k := 1) hi
  have hu := W.direct [7] (by decide +kernel) (by decide) (by
    intro j;exact ⟨7,by simp,hh j⟩)
  have hl : density (theta n) (indices H univ) id ≤ 1/7 := hu.trans (by decide +kernel)
  by_cases hm : Mark (H i)
  · have hb := W.witness hm
    rw [hi] at hb
    norm_num at hb
    have hd : density (theta n) (indices H (univ.filter fun k => Mark (H k))) id ≤
        density (theta n) (indices H univ) id := by
      apply avg_mono
      intro x
      exact flag_mono (by
        rintro ⟨d,h,hx⟩
        exact ⟨d,image_mono _ (filter_subset _ _) h,hx⟩)
    exact W.toFifth.close hl (hd.trans hl) hb (beta H) (by norm_num)
  refine W.charged seven_charge (hl.trans (by decide +kernel)) ?_
  intro j hj t ht
  have hn : ¬11 ∣ (H i).normalCore.index := fun h =>
    W.absent 11 (by decide) (by decide) (by decide) (h.trans ((H i).normalCore.index_dvd_card.trans W.div))
  have hd := mark_small_projection W.min (.inl hi) hn hm hj ht
  have he := not_coprime_of_disjoint (project_disjoint (W.part.disjoint
    (show i ≠ j from fun e => hm (e.symm ▸ hj))))
  rw [hi] at he
  have := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.not.mp he)
  have h7 : 7 ∣ t := (not_not.mp this).trans hd
  exact ⟨7,by simp,h7⟩

theorem nine {i : ι} (hi : (H i).index = 9) (ha : 7 ∣ (H i).normalCore.index) : Price29 n H := by
  refine W.charged nine_charge ?_ ?_
  swap
  · intro j _ t ht
    have := W.power Nat.prime_three (k := 2) hi j
    exact ⟨3,by simp,by omega⟩
  have hu := W.direct [9,84] (by decide +kernel) (by decide) (by
    intro j
    by_cases h : i = j
    · exact ⟨9,by simp,by rw [← h,hi]⟩
    simpa [ByList,or_and_right,exists_or] using nine_partner hi ha (W.part.disjoint h))
  exact hu.trans (by decide +kernel)

theorem eight {i : ι} (hi : (H i).index = 8) (hf : ¬HasSevenFactor (H i)) :
    Local29 n H := by
  have hp {j : ι} {d : ℕ} (h : i ≠ j) (hd : (H j ⊔ (H i).normalCore).index ∣ d) :
      ByList [8,28,42,70] d := by
    have hh := plain_eight W.min hi hf (W.part.disjoint h)
    simp only [ByList,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
    exact hh.imp (dvd_trans · hd) (Or.imp (dvd_trans · hd) (Or.imp (dvd_trans · hd) (dvd_trans · hd)))
  refine sums W.toFifth ?_ ?_ ?_ ?_ (beta H) (mass_mono H) (added_mono H)
  · have hu := W.direct [8,28,42,70] (by decide +kernel) (by decide) (by
      intro j
      by_cases h : i = j
      · exact ⟨8,by simp,by rw [← h,hi]⟩
      exact hp h (Subgroup.index_dvd_of_le le_sup_left))
    exact hu.trans (by decide +kernel)
  · intro d hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    have hc : Chosen (H j) := (mem_filter.mp hj).2
    by_cases hm : Mark (H j)
    · exact .inl (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩)
    have hne : i ≠ j := by
      have hh := (hc.resolve_left hm).1
      intro e;subst j;omega
    exact .inr (chosen_plain W.min hi hf hc hm (W.part.disjoint hne))
  · intro d hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    exact W.order _
  intro d hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  have hm : Mark (H j) := (mem_filter.mp hj).2
  obtain ⟨t,ht⟩ := hm.dvd
  refine ⟨W.order _,?_,W.witness hm⟩
  have := hp (j := j) (by intro h;subst j;omega) ((hm.factor_or_divides ht).resolve_left hf)
  simp [ByList,R,or_and_right,exists_or] at this ⊢
  omega

theorem ten {i : ι} (hi : (H i).index = 10)
    (ha : 7 ∣ (H i).normalCore.index) : Price29 n H := by
  refine W.charged tenActive_charge ?_ ?_
  swap
  · intro j _ t ht
    by_cases h : i = j
    · subst j;omega
    have := ten_partner hi ha (W.part.disjoint h)
    simp [ByList,or_and_right,exists_or]
    omega
  have hu := W.calc_list [10,45,42] (by decide +kernel) (by decide) (by
    intro j
    have hl := W.lower j
    have hh : 10 ∣ (H j).index ∨ 45 ∣ (H j).index ∨ 42 ∣ (H j).index := by
      by_cases h : i = j
      · exact .inl (by rw [← h,hi])
      exact ten_partner hi ha (W.part.disjoint h)
    rcases hh with hh | hh | hh
    · exact ⟨10,by simp,fun x => pass_dvd (by decide) (by omega) hh x⟩
    · exact ⟨45,by simp,fun x => pass_dvd (by decide) (by omega) hh x⟩
    exact ⟨42,by simp,fun x => pass_dvd (by decide) (by omega) hh x⟩)
  exact hu.trans (by decide +kernel)

theorem fifteen {i : ι} (hi : (H i).index = 15) (ha : 7 ∣ (H i).normalCore.index) :
    Price29 n H := by
  refine W.charged fifteen_charge ?_ ?_
  swap
  · intro j _ t ht
    by_cases h : i = j
    · subst j;omega
    have := fifteen_partner W.min hi ha (W.part.disjoint h)
    simp [ByList,or_and_right,exists_or]
    omega
  have hh := W.direct [15,21,35] (by decide +kernel) (by decide) (by
    intro j
    by_cases h : i = j
    · exact ⟨15,by simp,by rw [← h,hi]⟩
    simpa [ByList,or_and_right,exists_or] using fifteen_partner W.min hi ha (W.part.disjoint h))
  exact hh.trans (by decide +kernel)

end HerzogSchonheim.Exponents.Family
