module

public import HerzogSchonheim.TailTree
import all HerzogSchonheim.Uniform
import Mathlib.Tactic.Positivity

/-! # Exact prices for marked parts with constrained prime support -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {n : ℕ}

def ordinaryList : List ℕ → ℕ → ℚ
  | [], _ => 0
  | a::L, k => (k.lcm a:ℚ)⁻¹ + ordinaryList L k - ordinaryList L (k.lcm a)

theorem ordinary_list (hn : 0 < n) (L : List ℕ) (hd : ∀ a ∈ L, a ∣ n) {k : ℕ} (hk : k ∣ n) :
    cost n (L.toFinset.image (Nat.lcm k)) = ordinaryList L k := by
  induction L generalizing k with
  | nil => simp [cost,hits,ordinaryList]
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.forall_mem_cons.mp hd
    have hu := Nat.lcm_dvd hk ha
    have hh := cost_add_index (S := L.toFinset) (d := Nat.lcm k) hn a hu
    have he (j : ℕ) : (k.lcm a).lcm (k.lcm j) = (k.lcm a).lcm j := by
      rw [← Nat.lcm_assoc, Nat.lcm_comm (k.lcm a) k, ← Nat.lcm_assoc,Nat.lcm_self]
    simp only [he,ih hL hk,ih hL hu] at hh
    rw [List.toFinset_cons,ordinaryList,eq_sub_iff_add_eq]
    convert! hh using 4
    ext; simp

def pre (A : Finset ℕ) (t : ℕ) := A.filter (· < t)

def loss (A : Finset ℕ) (t : ℕ) :=
  (8/35 : ℚ) * ∑ i ∈ pre A t, ((7*i:ℕ):ℚ)⁻¹

def Charge (R : List ℕ) (A : Finset ℕ) (T : ℕ) (c : ℚ) : Prop :=
  let v := ordinaryList (R.map (7*·)) 1
  c ≤ 6/35 ∧ (∀ r ∈ R, 7*r ∣ 210^8) ∧
  (∀ i ∈ A, 7*i ∣ 210^8 ∧ ByList R i ∧ i < T) ∧
  v ≤ 2*(6/35-c) + loss A T ∧
  ∀ t ∈ Ico 1 T, ByList R t → (R = [2,3] → t ≠ 8) →
    v ≤ 2*(6/35-c) + loss A t + 6/35 * (t:ℚ)⁻¹

instance (R : List ℕ) (A : Finset ℕ) (T : ℕ) (c : ℚ) : Decidable (Charge R A T c) := by
  unfold Charge
  dsimp only
  infer_instance

set_option maxHeartbeats 3000000

theorem single_charge : Charge [2,3] {2,3,4,6,8,9,10,12,14,15,16,18,20} 21 (229/1470) := by
  decide +kernel

theorem double_charge : Charge [3,10] {3,6,9,10,12,15,18,20} 21 (11/70) := by
  decide +kernel

theorem triple_charge : Charge [6,10,15] {6,10,12,15,18,20,24,30} 33 (17/105) := by
  decide +kernel

theorem even_charge : Charge [8,10,12,18] {8,10,12,16,18,20,24,30,32,36,40} 41 (103/630) := by
  decide +kernel

theorem charge_bound {R : List ℕ} {A : Finset ℕ} {T : ℕ} {c : ℚ} (h : Charge R A T c)
    {t : ℕ} (ht : 0 < t) (hR : ByList R t) (hx : R = [2,3] → t ≠ 8) :
    ordinaryList (R.map (7*·)) 1 ≤ 2*(6/35-c) + loss A t + 6/35 * (t:ℚ)⁻¹ := by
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

theorem charge_ordinary (hn : 0 < n) (hpad : 210^8 ∣ n) (hrate : rate n = 8/35)
    {R : List ℕ} {A : Finset ℕ} {T : ℕ} {c : ℚ} (h : Charge R A T c)
    {D : Finset ℕ} {t : ℕ} (ht : 0 < t) (hR : ByList R t) (hx : R = [2,3] → t ≠ 8)
    (hd : ∀ d ∈ D, d ∣ n ∧ 7*t ≤ d ∧ ∃ u, d = 7*u ∧ ByList R u) :
    cost n D ≤ 2*(6/35-c) + 6/35 * (t:ℚ)⁻¹ := by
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
  rw [hrate,show E = _ from rfl,sum_image (show Set.InjOn (7*·) (pre A t) from
    fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left (by decide) hh)] at hu
  have hf := (hu.trans hh).trans (charge_bound h ht hR hx)
  unfold loss at hf
  linarith

end HerzogSchonheim.Exponents
