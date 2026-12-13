module

public import HerzogSchonheim.Family
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Charging marks against the smallest marked divisor -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {n : ℕ}

def loss (A : Finset ℕ) (t : ℕ) :=
  (32/145 : ℚ) * ∑ i ∈ pre A t, ((7*i:ℕ):ℚ)⁻¹

def Threshold (X : Finset ℕ) (R : List ℕ) (A : Finset ℕ) (T : ℕ) (c slope : ℚ) : Prop :=
  let v := ordinaryList (R.map (7*·)) 1
  c ≤ 658457/4060000 ∧ (∀ r ∈ R, 7*r ∣ 210^8) ∧
  (∀ i ∈ A, 7*i ∣ 210^8 ∧ ByList R i ∧ i < T) ∧
  v ≤ 50/59*(658457/4060000-c) + loss A T ∧
  ∀ t ∈ Ico 1 T, ByList R t → t ∉ X →
    v ≤ 50/59*(658457/4060000-c) + loss A t + slope * (t:ℚ)⁻¹

instance (X : Finset ℕ) (R : List ℕ) (A : Finset ℕ) (T : ℕ) (c slope : ℚ) : Decidable (Threshold X R A T c slope) := by
  unfold Threshold
  dsimp only
  infer_instance


abbrev ChargeTest (X : Finset ℕ) (R : List ℕ) (A : Finset ℕ) (T : ℕ) (c : ℚ) : Prop :=
  Threshold X R A T c (24/145)

instance (X : Finset ℕ) (R : List ℕ) (A : Finset ℕ) (T : ℕ) (c : ℚ) : Decidable (ChargeTest X R A T c) :=
  inferInstanceAs (Decidable (Threshold X R A T c (24/145)))

abbrev Charge := ChargeTest ∅

set_option maxHeartbeats 6000000

theorem charge_bound {R : List ℕ} {A : Finset ℕ} {T : ℕ} {c slope : ℚ} {X : Finset ℕ} (h : Threshold X R A T c slope) (hslope : 0 ≤ slope)
    {t : ℕ} (ht : 0 < t) (hR : ByList R t) (hx : t ∉ X) :
    ordinaryList (R.map (7*·)) 1 ≤ 50/59*(658457/4060000-c) + loss A t + slope * (t:ℚ)⁻¹ := by
  by_cases hu : t < T
  · exact h.2.2.2.2 _ (mem_Ico.mpr ⟨ht,hu⟩) hR hx
  have he : pre A t = pre A T := by
    ext d
    simp only [pre,mem_filter]
    refine and_congr_right fun hd => ?_
    have := (h.2.2.1 d hd).2.2
    omega
  rw [loss,he]
  exact le_add_of_le_of_nonneg h.2.2.2.1 (by positivity)

theorem charge_ordinary (hn : 0 < n) (hpad : 210^8 ∣ n) (hrate : 32/145 ≤ rate n)
    {R : List ℕ} {A : Finset ℕ} {T : ℕ} {c slope : ℚ} {X : Finset ℕ} (h : Threshold X R A T c slope) (hslope : 0 ≤ slope)
    {D : Finset ℕ} {t : ℕ} (ht : 0 < t) (hR : ByList R t) (hx : t ∉ X)
    (hd : ∀ d ∈ D, d ∣ n ∧ 7*t ≤ d ∧ ∃ u, d = 7*u ∧ ByList R u) :
    cost n D ≤ 50/59*(658457/4060000-c) + slope * (t:ℚ)⁻¹ := by
  let L := R.map (7*·)
  let E := (pre A t).image (7*·)
  have he (e : ℕ) (he : e ∈ E) : e ∣ n ∧ 0 < e ∧ e < 7*t ∧ ∃ u, e = 7*u ∧ ByList R u := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    obtain ⟨hu,hh,_⟩ := h.2.2.1 _ hi
    exact ⟨hu.trans hpad,Nat.pos_of_dvd_of_pos hu (by decide),by omega,i,rfl,hh⟩
  have hu := cost_add (D := D) (E := E) hn (fun d hd' => (hd d hd').1)
    (fun e he' => (he e he').1) (fun e hE d hD hde =>
      (he e hE).2.2.1.not_ge ((hd d hD).2.1.trans (Nat.le_of_dvd (he e hE).2.1 hde)))
  have hh : cost n (D ∪ E) ≤ cost n (L.toFinset.image (Nat.lcm 1)) := by
    refine cost_cover _ ?_
    intro d h'
    obtain ⟨u,rfl,r,hr,hrd⟩ := (mem_union.mp h').elim (fun h => (hd d h).2.2) (fun h => (he d h).2.2.2)
    exact ⟨_,mem_image.mpr ⟨7*r,List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩),rfl⟩,
      by simpa using mul_dvd_mul_left 7 hrd⟩
  have hl (a : ℕ) (ha : a ∈ L) : a ∣ n := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact (h.2.1 _ hr).trans hpad
  rw [ordinary_list hn L hl (one_dvd _)] at hh
  rw [show E = _ from rfl,sum_image (show Set.InjOn (7*·) (pre A t) from
    fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left (by decide) hh)] at hu
  have hu := (add_le_add_right (mul_le_mul_of_nonneg_right hrate (by
    exact sum_nonneg (fun _ _ => by positivity))) _).trans hu
  have hf := (hu.trans hh).trans (charge_bound h hslope ht hR hx)
  unfold loss at hf
  linarith

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {p : ℕ} (W : Family n p H g)
include W


theorem charged_test {X : Finset ℕ} {S : List ℕ} {A : Finset ℕ} {T : ℕ} {c : ℚ}
    (hc : ChargeTest X S A T c)
    (test : ∀ t ∈ X, ∃ L, LiftRow (S.map (7*·)) [] L (7*t) ∧
      upper L (S.map (7*·)) ≤ 50/59*(658457/4060000-c) + 24/145 * (t:ℚ)⁻¹)
    (hp : density (theta n) (indices H univ) id ≤ c)
    (hS : ∀ i, Mark (H i) → ∀ t, (H i).index = 7*t → ByList S t) : Price29 n H := by
  let β := mass H (marked H)
  let Z := univ.filter (fun i => Mark (H i))
  let D := indices H Z
  have hh : density (theta n) D id ≤ 50/59*(658457/4060000-c) + 24/145 * β := by
    rcases Z.eq_empty_or_nonempty with h0 | h
    · simp [D,indices,density,h0,flag,avg_const]
      linarith [hc.1,show 0 ≤ β from beta H]
    obtain ⟨i,hi,hl⟩ := exists_min_image Z (fun j => (H j).index) h
    obtain ⟨t,he⟩ := (mem_filter.mp hi).2.dvd
    have hu : 0 < t := by have := W.min _ (W.proper i);omega
    have hβ : 7 * ((H i).index:ℚ)⁻¹ ≤ β := W.witness (mem_filter.mp hi).2
    rw [he,Nat.cast_mul,mul_inv,← mul_assoc] at hβ
    norm_num at hβ
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hβ
      (by norm_num : (0:ℚ) ≤ 24/145)) (50/59*(658457/4060000-c)))
    have hd (d : ℕ) (h : d ∈ D) : d ∣ n ∧ 7*t ≤ d ∧ ∃ u, d = 7*u ∧ ByList S u := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨u,hu⟩ := (mem_filter.mp hj).2.dvd
      exact ⟨(H j).index_dvd_card.trans W.div,he.ge.trans (hl _ hj),u,hu,hS _ (mem_filter.mp hj).2 _ hu⟩
    by_cases hx : t ∈ X
    · obtain ⟨L,hL,hU⟩ := test _ hx
      refine (W.toFifth.lift_two (D := ∅) (M := D) hL (by simp) ?_).2.trans hU
      intro d h
      obtain ⟨hh,hl,u,hu,y,hy,hyu⟩ := hd _ h
      exact ⟨hh,⟨7*y,List.mem_map.mpr ⟨y,hy,rfl⟩,by rw [hu];exact mul_dvd_mul_left _ hyu⟩,hl⟩
    have hh := theta_le_cost (d := id) (S := D) W.pos ((by decide : 10 ∣ 210^8).trans W.pad)
      (fun d h => (hd d h).1)
    rw [image_id] at hh
    exact hh.trans (charge_ordinary W.pos W.pad W.toFifth.rate_lb hc (by norm_num) hu (hS _ (mem_filter.mp hi).2 _ he) hx hd)
  change density (theta n) (indices H univ) id + 59/50 * density (theta n) D id + (17/5600+3/10000) ≤
    3/4 * rate n * (1 + 59/50 * β)
  have he := W.toFifth.rate_lb
  linarith only [hh,hp,he,mul_le_mul_of_nonneg_right he (show 0 ≤ β from beta H)]

theorem charged {S : List ℕ} {A : Finset ℕ} {T : ℕ} {c : ℚ}
    (hc : Charge S A T c) (hp : density (theta n) (indices H univ) id ≤ c)
    (hS : ∀ i, Mark (H i) → ∀ t, (H i).index = 7*t → ByList S t) : Price29 n H :=
  W.charged_test hc (by simp) hp hS

end HerzogSchonheim.Exponents.Family
