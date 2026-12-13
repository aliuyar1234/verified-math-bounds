module

public import HerzogSchonheim.PackCharge
public import HerzogSchonheim.PackBlocks
public import HerzogSchonheim.MarkProjection
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Separate prices for the actions on eight, nine and ten letters -/

public section
namespace HerzogSchonheim.Exponents.Pack
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} {β : ℚ} (W : Pack n H g β)
include W

omit [Fintype ι] in
theorem pow_all {q k : ℕ} (hq : q.Prime) {i : ι} (hi : (H i).index = q^k) (j : ι) :
    q ∣ (H j).index := by
  by_cases e : i = j
  · subst j
    rw [hi]
    have := W.min _ (W.proper i)
    exact dvd_pow_self q (by intro h;rw [hi,h,pow_zero] at this;omega)
  obtain ⟨p,hp,hpi,hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.not_coprime e)
  rw [hi] at hpi
  exact (Nat.prime_dvd_prime_iff_eq hp hq |>.mp (hp.dvd_of_dvd_pow hpi)) ▸ hpj

theorem all_seven (h : ∀ i, 7 ∣ (H i).index) (h7 : ∀ i, (H i).index ≠ 7) :
    Margin n H β := by
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  have hu := W.calc_list [14,21,49] (by decide +kernel) (by decide) (by
    intro d hD
    have hl := (W.idx hD).2
    obtain ⟨i,_,rfl⟩ := mem_image.mp hD
    obtain ⟨t,ht⟩ := h i
    obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by have := h7 i;omega)
    have hh : 7*q ∣ (H i).index := by rw [ht];exact mul_dvd_mul_left _ hqt
    have hv : Implies (theta n) (H i).index (7*q) :=
      fun x => pass_dvd (Nat.mul_pos (by decide) hq.pos) (by omega) hh x
    rcases W.primes _ hq ((dvd_mul_left _ _).trans hh) with rfl | rfl | rfl | rfl
    · exact ⟨14,by simp,hv⟩
    · exact ⟨21,by simp,hv⟩
    · exact ⟨14,by simp,fun x hx => theta_implies n (b := 35) (by decide)
        (by decide) (by decide +kernel) x (hv x hx)⟩
    exact ⟨49,by simp,hv⟩)
  exact (add_le_add_left hu _).trans (by decide +kernel)

theorem seven {i : ι} (hi : (H i).index = 7) : Margin n H β := by
  have hh := W.pow_all (by decide : Nat.Prime 7) (k := 1) hi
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
    unfold Margin
    dsimp only
    linarith
  refine W.affordable (b := 49) (by decide) ?_ ((add_le_add_left hl _).trans (by decide +kernel))
  intro j hj
  obtain ⟨t,ht⟩ := hj.dvd
  have hn : ¬11 ∣ (H i).normalCore.index := fun h =>
    W.missing 11 (by decide) (h.trans ((H i).normalCore.index_dvd_card.trans W.div))
  have hd := mark_small_projection W.min (.inl hi) hn hm hj ht
  have he := not_coprime_of_disjoint (project_disjoint (W.disjoint
    (show i ≠ j from fun e => hm (e.symm ▸ hj))))
  rw [hi] at he
  have := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.not.mp he)
  have h7 : 7 ∣ t := (not_not.mp this).trans hd
  omega

theorem nine {i : ι} (hi : (H i).index = 9) (ha : 7 ∣ (H i).normalCore.index) : Margin n H β := by
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  have hu := W.direct [9,84] (by decide +kernel) (by decide) (by
    intro j
    by_cases h : i = j
    · exact ⟨9,by simp,by rw [← h,hi]⟩
    simpa [or_and_right,exists_or] using nine_partner hi ha (W.disjoint h))
  exact (add_le_add_left hu _).trans (by decide +kernel)

theorem eight {i : ι} (hi : (H i).index = 8) (hf : ¬HasSevenFactor (H i)) :
    Margin n H β := by
  have hp {j : ι} {d : ℕ} (h : i ≠ j) (hd : (H j ⊔ (H i).normalCore).index ∣ d) :
      ByList [8,28,42,70] d := by
    have hh := plain_eight W.min hi hf (W.disjoint h)
    simp only [ByList,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
    exact hh.imp (dvd_trans · hd) (Or.imp (dvd_trans · hd) (Or.imp (dvd_trans · hd) (dvd_trans · hd)))
  refine W.charged plain_charge ?_ ?_
  · have hu := W.direct [8,28,42,70] (by decide +kernel) (by decide) (by
      intro j
      by_cases h : i = j
      · exact ⟨8,by simp,by rw [← h,hi]⟩
      exact hp h (Subgroup.index_dvd_of_le le_sup_left))
    exact hu.trans (by decide +kernel)
  intro j hj t ht
  exact hp (j := j) (by intro h;subst j;omega) ((hj.factor_or_divides ht).resolve_left hf)

theorem ten {i : ι} (hi : (H i).index = 10)
    (ha : 7 ∣ (H i).normalCore.index) : Margin n H β := by
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  have hu := W.calc_list [10,45,42] (by decide +kernel) (by decide) (by
    intro d hD
    have hl := (W.idx hD).2
    obtain ⟨j,_,rfl⟩ := mem_image.mp hD
    have hh : 10 ∣ (H j).index ∨ 45 ∣ (H j).index ∨ 42 ∣ (H j).index := by
      by_cases h : i = j
      · exact .inl (by rw [← h,hi])
      exact ten_partner hi ha (W.disjoint h)
    rcases hh with hh | hh | hh
    · exact ⟨10,by simp,fun x => pass_dvd (by decide) (by omega) hh x⟩
    · exact ⟨45,by simp,fun x => pass_dvd (by decide) (by omega) hh x⟩
    exact ⟨42,by simp,fun x => pass_dvd (by decide) (by omega) hh x⟩)
  exact (add_le_add_left hu _).trans (by decide +kernel)

end HerzogSchonheim.Exponents.Pack
