module

public import HerzogSchonheim.TotalCharge
import all HerzogSchonheim.TailTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The entire tail with least index at least fifty-eight -/

public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

private def L := [63,75,80,84,90,96,100,108,147]
private def R := [60,70,72,98,105,112,135,162]
private def J := [150,180,210,216,240,270,288,294,315]

set_option maxHeartbeats 25000000 in
private theorem final_table :
    OverlapCheck L [2,3,5] ∧ checkList R 1 = true ∧ checkList J 1 = true ∧
    (∀ a ∈ R, a ∣ 210^8) ∧ (∀ a ∈ J, a ∣ 210^8) ∧
    upper L [2,3,5] + valueList R 1 - valueList J 1 ≤ 1237/10000 ∧
    (∀ a ∈ [6,10,14,15,21,35], 0 < a ∧ branch (L++R) [] [2,3,5,7] 58 6 a = true) ∧
    (∀ a ∈ J, 0 < a ∧ branch L [] [] 1 1 a = true ∧ branch R [] [] 1 1 a = true) := by
  unfold L R J
  decide +kernel

private theorem final_band {D : Finset ℕ} (W : Fifth n p)
    (hd : ∀ d ∈ D, d ∣ n ∧ 58 ≤ d ∧ ((p ∣ d ∧ ByList [2,3,5] d) ∨ ByList [6,10,14,15,21,35] d)) :
    density (theta n) D id ≤ 1237/10000 := by
  obtain ⟨hl,hr,hj,hR,hJ,hc,ht,hu⟩ := final_table
  let S := L.toFinset ∪ ([2,3,5].toFinset.image (· * p))
  have hs : density (theta n) S id ≤ upper L [2,3,5] := by
    refine W.computed hl ?_
    intro d h
    rcases mem_union.mp h with h | h
    · exact .inl ⟨_,List.mem_toFinset.mp h,fun _ => id⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact .inr ⟨_,List.mem_toFinset.mp hb,fun _ => id⟩
  have ha : density (theta n) D id + density (theta n) J.toFinset id ≤
      density (theta n) S id + density (theta n) R.toFinset id := by
    rw [density,density,density,density,← avg_add,← avg_add]
    apply avg_mono
    intro x
    have h1 : (∃ d ∈ D, Pass (theta n) (id d) x) →
        (∃ a ∈ S, Pass (theta n) (id a) x) ∨ ∃ b ∈ R.toFinset, Pass (theta n) (id b) x := by
      rintro ⟨d,h,hx⟩
      obtain ⟨hd,hm,h⟩ := hd d h
      rcases h with ⟨hp,b,hb,hbd⟩ | ⟨a,ha,had⟩
      · exact .inl ⟨_,mem_union_right _ (mem_image.mpr ⟨b,List.mem_toFinset.mpr hb,rfl⟩),
          W.move_divisor (hl.2.2.1 b hb) hd hp hbd x hx⟩
      by_cases hp : p ∣ d
      · have hb : ByList [2,3,5] d := by
          simp [ByList,or_and_right,exists_or]
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        obtain ⟨b,hb,hbd⟩ := hb
        exact .inl ⟨_,mem_union_right _ (mem_image.mpr ⟨b,List.mem_toFinset.mpr hb,rfl⟩),
          W.move_divisor (hl.2.2.1 b hb) hd hp hbd x hx⟩
      obtain ⟨b,hb,hb'⟩ := branch_sound (n := n) (ht a ha).1 (ht a ha).2
        (W.smooth hd hp) hm (by simp) (by omega) had
      rcases List.mem_append.mp hb with he | he
      · exact .inl ⟨b,mem_union_left _ (List.mem_toFinset.mpr he),hb' x hx⟩
      exact .inr ⟨b,List.mem_toFinset.mpr he,hb' x hx⟩
    have h2 : (∃ a ∈ J.toFinset, Pass (theta n) (id a) x) →
        (∃ a ∈ S, Pass (theta n) (id a) x) ∧ ∃ b ∈ R.toFinset, Pass (theta n) (id b) x := by
      rintro ⟨a,h,hx⟩
      obtain ⟨hp,hl,hr⟩ := hu a (List.mem_toFinset.mp h)
      have hh {V : List ℕ} (he : branch V [] [] 1 1 a = true) :
          ∃ b ∈ V.toFinset, Pass (theta n) (id b) x := by
        rw [branch] at he
        split at he
        · rename_i hb; simp at hb; omega
        obtain ⟨b,hb,hde⟩ := List.any_eq_true.mp he
        obtain ⟨h1,h2⟩ := of_decide_eq_true hde
        exact ⟨b,List.mem_toFinset.mpr hb,extended_shift n hp h1 h2 x hx⟩
      obtain ⟨b,hb,hx'⟩ := hh hl
      exact ⟨⟨b,mem_union_left _ hb,hx'⟩,hh hr⟩
    generalize (∃ d ∈ D, Pass (theta n) (id d) x) = H at *
    generalize (∃ a ∈ J.toFinset, Pass (theta n) (id a) x) = K at *
    generalize (∃ a ∈ S, Pass (theta n) (id a) x) = P at *
    generalize (∃ b ∈ R.toFinset, Pass (theta n) (id b) x) = Q at *
    by_cases h : H <;> by_cases k : K <;> by_cases l : P <;> by_cases m : Q <;>
      simp [h,k,l,m,flag] at h1 h2 ⊢
  rw [W.tab R hR hr,W.tab J hJ hj] at ha
  linarith only [ha,hs,hc]

variable (W : Family n p H g)
include W

set_option maxHeartbeats 1500000 in
private theorem common_factor (hm : ∀ i, 58 ≤ (H i).index) {b : ℕ}
    (hb : b ∈ [2,3,5]) (hh : ∀ i, b ∣ (H i).index) : Price29 n H := by
  apply W.basic
  let D := indices H univ
  let E := ({1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,21,24,25,27,28} : Finset ℕ).filter (fun j => j*b < 58)
  have he : ∀ j ∈ E, 0 < j ∧ j*b ∣ 210^8 ∧ j*b < 58 := (by decide +kernel :
    ∀ b ∈ [2,3,5], ∀ j ∈ ({1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,21,24,25,27,28} : Finset ℕ).filter
      (fun j => j*b < 58), 0 < j ∧ j*b ∣ 210^8 ∧ j*b < 58) _ hb
  have hc : (b:ℚ)⁻¹ ≤ 11331/100000 + 32/145 * ∑ j ∈ E, ((j*b:ℕ):ℚ)⁻¹ := (by decide +kernel :
    ∀ b ∈ ([2,3,5] : List ℕ), (b:ℚ)⁻¹ ≤ 11331/100000 + 32/145 * ∑ j ∈
      ({1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,21,24,25,27,28} : Finset ℕ).filter (fun j => j*b < 58),
      ((j*b:ℕ):ℚ)⁻¹) _ hb
  have hp := (by decide : ∀ b ∈ [2,3,5], 0 < b) _ hb
  have hb' := ((by decide : ∀ b ∈ [2,3,5], b ∣ 210^8) _ hb).trans W.pad
  let V := E.image (· * b)
  have hd (d : ℕ) (h : d ∈ D) : d ∣ n ∧ b ∣ d ∧ 58 ≤ d := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨W.order _,hh _,hm i⟩
  have hv (d : ℕ) (h : d ∈ V) : d ∣ n ∧ b ∣ d ∧ 0 < d ∧ d < 58 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨(he j hj).2.1.trans W.pad,dvd_mul_left _ _,Nat.mul_pos (he j hj).1 hp,(he j hj).2.2⟩
  have hu := cost_add W.pos (D := D) (E := V) (fun d h => (hd d h).1)
    (fun e h => (hv e h).1) (fun e h d h' hde =>
      (hv e h).2.2.2.not_ge ((hd d h').2.2.trans (Nat.le_of_dvd (hv e h).2.2.1 hde)))
  have ht := hu.trans (cost_cover n (E := {b}) (fun d h => ⟨_,mem_singleton_self _,
    (mem_union.mp h).elim (fun h => (hd _ h).2.1) (fun h => (hv _ h).2.1)⟩))
  rw [cost_one W.pos hb',show V = _ from rfl,sum_image (show Set.InjOn (· * b) (E : Set ℕ) from
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp h)] at ht
  have ha := theta_le_cost (d := id) (S := D) W.pos W.toFifth.h10 (fun d h => (hd _ h).1)
  rw [image_id] at ha
  change density (theta n) D id ≤ _
  linarith only [ht,ha,hc,mul_le_mul_of_nonneg_right W.toFifth.rate_lb
    (show 0 ≤ ∑ j ∈ E, ((j*b:ℕ):ℚ)⁻¹ from sum_nonneg fun _ _ => by positivity)]

omit [Fintype ι] in
theorem multiple (q : ℕ) (h : ¬∀ i, q ∣ (H i).index) {j : ι} (hp : ¬p ∣ (H j).index) :
    (q ≠ 2 ∧ 2 ∣ (H j).index) ∨ (q ≠ 3 ∧ 3 ∣ (H j).index) ∨
    (q ≠ 5 ∧ 5 ∣ (H j).index) ∨ (q ≠ 7 ∧ 7 ∣ (H j).index) := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨r,hr,hj,hri⟩ := W.shared (j := j) (k := i)
  have he : q ≠ r := fun e => hi (e.symm ▸ hri)
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> tauto

omit [Fintype ι] in
theorem mark_support {i : ι} (hp : ¬p ∣ (H i).index) (h7 : ¬7 ∣ (H i).index)
    (j : ι) : 2 ∣ (H j).index ∨ 3 ∣ (H j).index ∨ 5 ∣ (H j).index := by
  obtain ⟨r,hr,hj,hri⟩ := W.shared (j := j) (k := i)
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> tauto

theorem big (hm : ∀ i, 58 ≤ (H i).index) {i : ι} (hp : ¬p ∣ (H i).index)
    (h7 : ¬7 ∣ (H i).index) : Price29 n H := by
  by_cases h2 : ∀ j, 2 ∣ (H j).index
  · exact W.common_factor hm (b := 2) (by simp) h2
  by_cases h3 : ∀ j, 3 ∣ (H j).index
  · exact W.common_factor hm (b := 3) (by simp) h3
  by_cases h5 : ∀ j, 5 ∣ (H j).index
  · exact W.common_factor hm (b := 5) (by simp) h5
  refine W.all_fee (final_band W.toFifth ?_) ?_
  · intro d hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    refine ⟨W.order _,hm _,?_⟩
    by_cases h : p ∣ (H j).index
    · refine .inl ⟨h,?_⟩
      simpa [ByList,or_and_right,exists_or] using W.mark_support hp h7 j
    right
    have := W.multiple 2 h2 h
    have := W.multiple 3 h3 h
    have := W.multiple 5 h5 h
    have := W.mark_support hp h7 j
    simp [ByList,or_and_right,exists_or]
    omega
  intro j _ t ht
  have := W.mark_support hp h7 j
  simp [ByList,or_and_right,exists_or]
  omega

end HerzogSchonheim.Exponents.Family
