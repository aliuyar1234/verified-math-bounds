module

public import HerzogSchonheim.EightActive
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Disjoint families supported on the four smallest primes -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
variable {n b : ℕ}

namespace Pack

private theorem early_bound (r : ℕ) (hr : 0 < r) :
    1 ≤ (113/500:ℚ) * (∑ i ∈ early r, (i:ℚ)⁻¹) + 292/1000 + 11865/10000 * (r:ℚ)⁻¹ := by
  by_cases h : r ≤ 15
  · exact (by decide +kernel : ∀ t ∈ Icc 1 15, 1 ≤ (113/500:ℚ) * (∑ i ∈ early t, (i:ℚ)⁻¹) +
      292/1000 + 11865/10000 * (t:ℚ)⁻¹) r (mem_Icc.mpr ⟨hr,h⟩)
  have he : early r = early 16 := by
    ext x
    simp only [early,mem_filter]
    refine and_congr_right fun hx => ?_
    have ht : ∀ x ∈ ({1,2,3,4,5,6,7,8,9,10,12,14,15} : Finset ℕ), x ≤ 15 := by decide
    have := ht x hx
    omega
  rw [he]
  exact le_add_of_le_of_nonneg (by decide +kernel) (by positivity)

private theorem early_dvd (r : ℕ) : ∀ i ∈ early r, i ∣ 210^5 ∧ 0 < i ∧ i < r := by
  intro i hi
  obtain ⟨h,h'⟩ := mem_filter.mp hi
  have he : ∀ t ∈ ({1,2,3,4,5,6,7,8,9,10,12,14,15} : Finset ℕ), t ∣ 210^5 ∧ 0 < t := by decide
  exact ⟨(he i h).1,(he i h).2,h'⟩

private theorem early_charge {D : Finset ℕ} (hn : 0 < n) (hrate : 113/500 ≤ rate n)
    (hb : b*210^5 ∣ n) (hd : ∀ d ∈ D, d ∣ n) (hc : ∀ d ∈ D, b ∣ d)
    {r : ℕ} (hr : 0 < r) (hmin : ∀ d ∈ D, b*r ≤ d) :
    (b:ℚ) * cost n D ≤ 292/1000 + 11865/10000 * (r:ℚ)⁻¹ := by
  have hd' := (dvd_mul_right b (210^5)).trans hb
  have hp := Nat.pos_of_dvd_of_pos hd' hn
  let E := (early r).image (fun i => b*i)
  have he (e : ℕ) (h : e ∈ E) : e ∣ n ∧ b ∣ e ∧ 0 < e ∧ e < b*r := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hl,hr'⟩ := early_dvd r i hi
    exact ⟨(mul_dvd_mul_left b hu).trans hb,dvd_mul_right _ _,Nat.mul_pos hp hl,
      Nat.mul_lt_mul_of_pos_left hr' hp⟩
  have hh := cost_add hn hd (E := E) (fun e h => (he e h).1)
    (fun e h d hD hde => (he e h).2.2.2.not_ge ((hmin d hD).trans
      (Nat.le_of_dvd (he e h).2.2.1 hde)))
  have hu : cost n (D ∪ E) ≤ cost n {b} := cost_cover n fun d h =>
    ⟨b,mem_singleton_self _,(mem_union.mp h).elim (hc d) fun h => (he d h).2.1⟩
  have heq : ∑ e ∈ E, (e:ℚ)⁻¹ = (b:ℚ)⁻¹ * ∑ i ∈ early r, (i:ℚ)⁻¹ := by
    rw [show E = _ from rfl,sum_image (show Set.InjOn (fun i => b*i) (early r) from
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h),mul_sum]
    exact sum_congr rfl fun i _ => by rw [Nat.cast_mul,mul_inv]
  rw [heq] at hh
  have hh := (add_le_add_right (mul_le_mul_of_nonneg_right hrate (by
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))) _).trans hh
  rw [cost_one hn hd'] at hu
  have hv := mul_le_mul_of_nonneg_left (hh.trans hu) (Nat.cast_nonneg (α := ℚ) b)
  have h0 : (b:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [mul_add,mul_left_comm (b:ℚ) (113/500),← mul_assoc (b:ℚ) (b:ℚ)⁻¹,mul_inv_cancel₀ h0,one_mul] at hv
  linarith [early_bound r hr]

end Pack

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G}

structure Pack (n : ℕ) (H : ι → Subgroup G) (g : ι → G) (β : ℚ) : Prop where
  pos : 0 < n
  pad : 210^8 ∣ n
  div : Nat.card G ∣ n
  rate_lb : 113/500 ≤ rate n
  missing : ∀ q ∈ [11,17,19], ¬q ∣ n
  primes : ∀ {i} (q : ℕ), q.Prime → q ∣ (H i).index → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7
  min : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index
  disjoint : ∀ {i j}, i ≠ j → Disjoint (g i • (H i : Set G)) (g j • (H j : Set G))
  proper : ∀ i, H i ≠ ⊤
  nonneg : 0 ≤ β
  witness : ∀ {i}, Mark (H i) → 7 * ((H i).index:ℚ)⁻¹ ≤ β

def Margin (n : ℕ) (H : ι → Subgroup G) (β : ℚ) : Prop :=
  let Z := univ.filter fun i => Mark (H i)
  density (theta n) (indices H univ) id + 69/100 * density (theta n) (indices H Z) id ≤
    819/5000 + 69/100 * (339/2000 * β)

namespace Pack
variable {β : ℚ} (W : Pack n H g β)
include W

omit [Fintype ι] in
theorem not_coprime {i j : ι} (h : i ≠ j) : ¬(H i).index.Coprime (H j).index :=
  not_coprime_of_disjoint (W.disjoint h)

theorem marked_charge (hb : b*210^5 ∣ n) (hp : 0 < b) (hc : ∀ i, Mark (H i) → b ∣ (H i).index) :
    let S := univ.filter fun i => Mark (H i)
    density (theta n) (indices H S) id ≤ (292/1000:ℚ) / b + 339/2000 * β := by
  have hn := W.pos
  have hrate := W.rate_lb
  have hd := W.div
  have hβ := W.nonneg
  intro S
  let D := indices H S
  rcases S.eq_empty_or_nonempty with h0 | h
  · simp [indices,h0,density,avg_const,flag]
    positivity
  obtain ⟨i,hi,hl⟩ := exists_min_image S (fun j => (H j).index) h
  obtain ⟨r,hr⟩ := hc i (mem_filter.mp hi).2
  have hpos : 0 < (H i).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hr' : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ hpos)
  have hd' (d : ℕ) (h : d ∈ D) : d ∣ n ∧ b ∣ d ∧ b*r ≤ d := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨(H j).index_dvd_card.trans hd,hc _ (mem_filter.mp hj).2,hr.ge.trans (hl _ hj)⟩
  have h10 : 10 ∣ n := ((by decide : 10 ∣ 210^5).trans (dvd_mul_left _ _)).trans hb
  have hu := theta_le_cost (d := id) (S := D) hn h10 (fun d h => (hd' d h).1)
  rw [image_id] at hu
  have hh := early_charge (D := D) hn hrate hb (fun d h => (hd' d h).1) (fun d h => (hd' d h).2.1)
    hr' (fun d h => (hd' d h).2.2)
  have hm : 7 * ((H i).index:ℚ)⁻¹ ≤ β := W.witness (mem_filter.mp hi).2
  have hm' := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℚ) b)
  rw [hr,Nat.cast_mul,mul_inv, mul_left_comm (b:ℚ) 7,← mul_assoc (b:ℚ) (b:ℚ)⁻¹,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'),one_mul] at hm'
  refine hu.trans ?_
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp : (0:ℚ) < b)
  rw [mul_add,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  linarith


omit [Finite G] in
theorem idx {d : ℕ} (h : d ∈ indices H univ) : d ∣ n ∧ 7 ≤ d := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨(H i).index_dvd_card.trans W.div,W.min _ (W.proper i)⟩

omit [Finite G] in
theorem calc_list (L : List ℕ) (ht : checkList L 1 = true)
    (hd : ∀ a ∈ L, a ∣ 210^8)
    (hc : ∀ d ∈ indices H univ, ∃ a ∈ L, Implies (theta n) d a) :
    density (theta n) (indices H univ) id ≤ valueList L 1 := by
  have hs := (theta_scheme W.pos ((by decide : 10 ∣ 210^8).trans W.pad)).1
  rw [← theta_table hs L (fun a h => (hd a h).trans W.pad) ht]
  apply avg_mono
  intro x
  apply flag_mono
  rintro ⟨d,h,hx⟩
  obtain ⟨a,ha,hh⟩ := hc d h
  exact ⟨a,List.mem_toFinset.mpr ha,hh x hx⟩

theorem affordable {b : ℕ} (hb : b ∣ 210^3)
    (hc : ∀ i, Mark (H i) → b ∣ (H i).index)
    (h : density (theta n) (indices H univ) id + 202/1000 / b ≤ 819/5000) :
    Margin n H β := by
  have he : b*210^5 ∣ n := (mul_dvd_mul_right hb (210^5)).trans W.pad
  have hh := W.marked_charge he (Nat.pos_of_dvd_of_pos hb (by decide)) hc
  unfold Margin
  dsimp only
  rw [div_eq_mul_inv (292/1000:ℚ)] at hh
  rw [div_eq_mul_inv (202/1000:ℚ)] at h
  linarith [(show 0 ≤ (b:ℚ)⁻¹ by positivity)]

end Pack
end HerzogSchonheim.Exponents
