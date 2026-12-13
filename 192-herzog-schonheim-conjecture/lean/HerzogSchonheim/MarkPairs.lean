module

public import HerzogSchonheim.MarkFourteen
public import HerzogSchonheim.EightNine
import all HerzogSchonheim.EightNine
import all HerzogSchonheim.MarkedDescent
import all HerzogSchonheim.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The eight- and nine-point images of order prime to seven -/

public section
namespace HerzogSchonheim.Exponents.SevenData
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n m : ℕ}

private def earlyPair (m r : ℕ) :=
  ({8,9,12,16,18,24,27,32,36,40,45,48,54,56,60,63} : Finset ℕ).filter
    (fun d => d < r ∧ (m ∣ d ∨ 12 ∣ d))

set_option maxHeartbeats 1500000 in
private theorem pair_loss (hm : m = 8 ∨ m = 9) {r : ℕ} (hr : 0 < r)
    (h : m ∣ r ∨ 12 ∣ r) :
    (1/42 : ℚ) ≤ 8/35 * (∑ e ∈ earlyPair m r, ((7*e:ℕ):ℚ)⁻¹) +
      (1/105 + 6/35 * (r:ℚ)⁻¹) := by
  by_cases hu : r ≤ 63
  · have hh : ∀ a ∈ [8,9], ∀ b ∈ Icc 1 63, (a ∣ b ∨ 12 ∣ b) →
        (1/42 : ℚ) ≤ 8/35 * (∑ e ∈ earlyPair a b, ((7*e:ℕ):ℚ)⁻¹) +
          (1/105 + 6/35 * (b:ℚ)⁻¹) := by decide +kernel
    exact hh _ (by simpa using hm) _ (mem_Icc.mpr ⟨hr,hu⟩) h
  have he : earlyPair m r = earlyPair m 64 := by
    ext d
    simp only [earlyPair,mem_filter]
    refine and_congr_right fun hd => ?_
    have ht : ∀ d ∈ ({8,9,12,16,18,24,27,32,36,40,45,48,54,56,60,63} : Finset ℕ),
      d ≤ 63 := by decide
    have := ht d hd
    omega
  rw [he,← add_assoc]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rcases hm with rfl | rfl <;> decide +kernel

private theorem pair_seven (hn : 0 < n) (hpad : 210^8 ∣ n) (hm : m = 8 ∨ m = 9) :
    cost n {7*m,7*12} ≤ 1/42 := by
  have h12 := (by decide : 7*12 ∣ 210^8).trans hpad
  have hd : 7*m ∣ n := dvd_trans (by rcases hm with rfl | rfl <;> decide : 7*m ∣ 210^8) hpad
  have he := cost_add_index (S := {7*12}) (d := id) hn (7*m) hd
  simp only [image_insert,image_singleton,id_eq,cost_one hn (Nat.lcm_dvd hd h12),cost_one hn h12] at he
  rcases hm with rfl | rfl <;> norm_num at he <;> linarith

theorem pair_marked (W : SevenData n H g) (hm : m = 8 ∨ m = 9)
    (hd : ∀ j, m ∣ (H j).index ∨ 12 ∣ (H j).index) : MarkPrice n H := by
  have h10 := (by decide : 10 ∣ 210^8).trans W.pad
  let S := univ.filter (fun j => Mark (H j))
  let D := indices H S
  have hu : density (theta n) (indices H univ) id ≤ 1/6 := by
    have hh := theta_le_cost W.pos h10 (S := indices H univ) (d := id) (fun d h => (W.idx h).1)
    rw [image_id] at hh
    refine hh.trans ((cost_cover _ ?_).trans (pair_small W.pos ((by decide : 30^8 ∣ 210^8).trans W.pad) hm))
    rintro d h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (hd j).elim (fun h => ⟨_,mem_insert_self _ _,h⟩) (fun h => ⟨12,by simp,h⟩)
  have he (d : ℕ) (h : d ∈ D) : d ∣ n ∧ (7*m ∣ d ∨ 7*12 ∣ d) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have h7 := (mem_filter.mp hj).2.dvd
    have hcp : Nat.Coprime 7 m := by rcases hm with rfl | rfl <;> decide
    exact ⟨(H j).index_dvd_card.trans W.div,(hd j).imp (hcp.mul_dvd_of_dvd_of_dvd h7)
      ((by decide : Nat.Coprime 7 12).mul_dvd_of_dvd_of_dvd h7)⟩
  have hv : density (theta n) D id ≤ 1/105 + 6/35 * mass H S := by
    rcases S.eq_empty_or_nonempty with h0 | h
    · norm_num [D,indices,density,h0,flag,avg_const,mass]
    obtain ⟨i,hi,hl⟩ := exists_min_image S (fun j => (H j).index) h
    have hi' : (H i).index ∈ D := mem_image.mpr ⟨i,hi,rfl⟩
    obtain ⟨r,hr⟩ := (mem_filter.mp hi).2.dvd
    have hr' : 0 < r := by have := W.min _ (W.proper i);omega
    have he' := (he _ hi').2
    rw [hr,Nat.mul_dvd_mul_iff_left (by decide : 0 < 7),Nat.mul_dvd_mul_iff_left
      (by decide : 0 < 7)] at he'
    have hβ : 7 * ((H i).index:ℚ)⁻¹ ≤ mass H S := mark_mass W.part W.min (mem_filter.mp hi).2
    rw [hr,Nat.cast_mul,mul_inv,← mul_assoc] at hβ
    norm_num at hβ
    let E := (earlyPair m r).image (7*·)
    have hE (e : ℕ) (h : e ∈ E) : e ∣ n ∧ 0 < e ∧ e < 7*r ∧ (7*m ∣ e ∨ 7*12 ∣ e) := by
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      obtain ⟨h0,h1,h2⟩ := mem_filter.mp hd
      have ht : ∀ t ∈ ({8,9,12,16,18,24,27,32,36,40,45,48,54,56,60,63} : Finset ℕ),
          7*t ∣ 210^8 ∧ 0 < 7*t := by decide
      exact ⟨(ht d h0).1.trans W.pad,(ht d h0).2,by omega,h2.imp (mul_dvd_mul_left 7)
        (mul_dvd_mul_left 7)⟩
    have hh := cost_add (D := D) (E := E) W.pos (fun d h => (he _ h).1)
      (fun e h => (hE _ h).1) (by
        intro e h d hd hde
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
        exact (hE _ h).2.2.1.not_ge ((hr.ge.trans (hl j hj)).trans (Nat.le_of_dvd (hE _ h).2.1 hde)))
    have hh' := hh.trans ((cost_cover _ (by
      intro d h
      have h' := (mem_union.mp h).elim (fun h => (he d h).2) (fun h => (hE d h).2.2.2)
      exact h'.elim (fun hh => ⟨_,mem_insert_self _ _,hh⟩) (fun hh => ⟨7*12,by simp,hh⟩))).trans
        (pair_seven W.pos W.pad hm))
    rw [W.rate_eq,show E = _ from rfl,sum_image (show Set.InjOn (7*·) (earlyPair m r) from
      fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left (by decide) hh)] at hh'
    have hh'' := theta_le_cost W.pos h10 (S := D) (d := id) (fun d h => (he _ h).1)
    rw [image_id] at hh''
    linarith only [hh',hh'',pair_loss hm hr' he',hβ]
  unfold MarkPrice
  dsimp only
  rw [W.rate_eq]
  unfold D S at hv
  linarith

theorem tiny_inactive (W : SevenData n H g) {i : ι} (hi : (H i).index = 8 ∨ (H i).index = 9)
    (ha : ¬7 ∣ (H i).normalCore.index) : MarkPrice n H := by
  refine W.pair_marked hi ?_
  intro j
  obtain ⟨d,hd,hd'⟩ := W.part.eight_nine_cover W.min hi ha _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl
  · exact .inl hd'
  exact .inr hd'

end HerzogSchonheim.Exponents.SevenData
