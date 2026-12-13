module

public import HerzogSchonheim.Pack
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Charging marks against the smallest marked divisor -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Pack
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {n : ℕ}

def loss (A : Finset ℕ) (t : ℕ) :=
  (113/500 : ℚ) * ∑ i ∈ pre A t, ((7*i:ℕ):ℚ)⁻¹

def Charge (R : List ℕ) (A : Finset ℕ) (T : ℕ) (c : ℚ) : Prop :=
  let v := ordinaryList (R.map (7*·)) 1
  c ≤ 819/5000 ∧ (∀ r ∈ R, 7*r ∣ 210^8) ∧
  (∀ i ∈ A, 7*i ∣ 210^8 ∧ ByList R i ∧ i < T) ∧
  v ≤ 100/69*(819/5000-c) + loss A T ∧
  ∀ t ∈ Ico 1 T, ByList R t →
    v ≤ 100/69*(819/5000-c) + loss A t + 339/2000 * (t:ℚ)⁻¹

instance (R : List ℕ) (A : Finset ℕ) (T : ℕ) (c : ℚ) : Decidable (Charge R A T c) := by
  unfold Charge
  dsimp only
  infer_instance


set_option maxHeartbeats 6000000

theorem smooth_charge : Charge [9,10,12,15,16,25] {9,10,12,15,16,18,20,24,25} 26 (59/405) := by
  decide +kernel

theorem ten_charge : Charge [10,15,16,25,36] {10,15,16,20,25,30} 31 (3/20) := by
  decide +kernel

theorem double_charge : Charge [3,10] {3} 4 (13/100) := by
  decide +kernel

theorem triple_charge : Charge [6,10,15] {6,10,12,15,18,20} 21 (149/1000) := by
  decide +kernel

theorem single_charge : Charge [2,3] {2,3,4,6,8,9,10,12,14,15,16,18} 19 (617/4410) := by
  decide +kernel

theorem mixed_charge : Charge [2,15] {2,4,6,8,10,12,14,15,16,18,20} 21 (319/2205) := by
  decide +kernel

theorem plain_charge : Charge [8,28,42,70] {8,16,24,28,32,40} 41 (13/84) := by
  decide +kernel

theorem seven_charge : Charge [7,8] {7,8} 9 (1/7) := by
  decide +kernel

theorem charge_bound {R : List ℕ} {A : Finset ℕ} {T : ℕ} {c : ℚ} (h : Charge R A T c)
    {t : ℕ} (ht : 0 < t) (hR : ByList R t) :
    ordinaryList (R.map (7*·)) 1 ≤ 100/69*(819/5000-c) + loss A t + 339/2000 * (t:ℚ)⁻¹ := by
  by_cases hu : t < T
  · exact h.2.2.2.2 _ (mem_Ico.mpr ⟨ht,hu⟩) hR
  have he : pre A t = pre A T := by
    ext d
    simp only [pre,mem_filter]
    refine and_congr_right fun hd => ?_
    have := (h.2.2.1 d hd).2.2
    omega
  rw [loss,he]
  exact le_add_of_le_of_nonneg h.2.2.2.1 (by positivity)

theorem charge_ordinary (hn : 0 < n) (hpad : 210^8 ∣ n) (hrate : 113/500 ≤ rate n)
    {R : List ℕ} {A : Finset ℕ} {T : ℕ} {c : ℚ} (h : Charge R A T c)
    {D : Finset ℕ} {t : ℕ} (ht : 0 < t) (hR : ByList R t)
    (hd : ∀ d ∈ D, d ∣ n ∧ 7*t ≤ d ∧ ∃ u, d = 7*u ∧ ByList R u) :
    cost n D ≤ 100/69*(819/5000-c) + 339/2000 * (t:ℚ)⁻¹ := by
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
  have hf := (hu.trans hh).trans (charge_bound h ht hR)
  unfold loss at hf
  linarith

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {β : ℚ} (W : Pack n H g β)
include W


omit [Finite G] in
theorem charged {S : List ℕ} {A : Finset ℕ} {T : ℕ} {c : ℚ}
    (hc : Charge S A T c) (hp : density (theta n) (indices H univ) id ≤ c)
    (hS : ∀ i, Mark (H i) → ∀ t, (H i).index = 7*t → ByList S t) : Margin n H β := by
  let Z := univ.filter (fun i => Mark (H i))
  let D := indices H Z
  have hh : density (theta n) D id ≤ 100/69*(819/5000-c) + 339/2000 * β := by
    rcases Z.eq_empty_or_nonempty with h0 | h
    · simp [D,indices,density,h0,flag,avg_const]
      linarith [hc.1,W.nonneg]
    obtain ⟨i,hi,hl⟩ := exists_min_image Z (fun j => (H j).index) h
    obtain ⟨t,he⟩ := (mem_filter.mp hi).2.dvd
    have hu : 0 < t := by have := W.min _ (W.proper i);omega
    have hβ : 7 * ((H i).index:ℚ)⁻¹ ≤ β := W.witness (mem_filter.mp hi).2
    rw [he,Nat.cast_mul,mul_inv,← mul_assoc] at hβ
    norm_num at hβ
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hβ
      (by norm_num : (0:ℚ) ≤ 339/2000)) (100/69*(819/5000-c)))
    have hd (d : ℕ) (h : d ∈ D) : d ∣ n ∧ 7*t ≤ d ∧ ∃ u, d = 7*u ∧ ByList S u := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨u,hu⟩ := (mem_filter.mp hj).2.dvd
      exact ⟨(H j).index_dvd_card.trans W.div,he.ge.trans (hl _ hj),u,hu,hS _ (mem_filter.mp hj).2 _ hu⟩
    have hh := theta_le_cost (d := id) (S := D) W.pos ((by decide : 10 ∣ 210^8).trans W.pad)
      (fun d h => (hd d h).1)
    rw [image_id] at hh
    exact hh.trans (charge_ordinary W.pos W.pad W.rate_lb hc hu (hS _ (mem_filter.mp hi).2 _ he) hd)
  unfold Margin
  dsimp only
  unfold D Z at hh
  linarith

end HerzogSchonheim.Exponents.Pack
