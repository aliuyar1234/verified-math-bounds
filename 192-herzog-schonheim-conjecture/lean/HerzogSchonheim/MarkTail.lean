module

public import HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Charging the marked subfamily against its least index -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {n b : ℕ}

def early (r : ℕ) := ({1,2,3,4,5,6,7,8,9,10,12,14,15} : Finset ℕ).filter (· < r)

private theorem early_bound (r : ℕ) (hr : 0 < r) :
    1 ≤ (8/35:ℚ) * (∑ i ∈ early r, (i:ℚ)⁻¹) + 36/125 + 6/5 * (r:ℚ)⁻¹ := by
  by_cases h : r ≤ 15
  · exact (by decide +kernel : ∀ t ∈ Icc 1 15, 1 ≤ (8/35:ℚ) * (∑ i ∈ early t, (i:ℚ)⁻¹) +
      36/125 + 6/5 * (t:ℚ)⁻¹) r (mem_Icc.mpr ⟨hr,h⟩)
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

private theorem early_charge {D : Finset ℕ} (hn : 0 < n) (hrate : rate n = 8/35)
    (hb : b*210^5 ∣ n) (hd : ∀ d ∈ D, d ∣ n) (hc : ∀ d ∈ D, b ∣ d)
    {r : ℕ} (hr : 0 < r) (hmin : ∀ d ∈ D, b*r ≤ d) :
    (b:ℚ) * cost n D ≤ 36/125 + 6/5 * (r:ℚ)⁻¹ := by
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
  rw [hrate,heq] at hh
  rw [cost_one hn hd'] at hu
  have hv := mul_le_mul_of_nonneg_left (hh.trans hu) (Nat.cast_nonneg (α := ℚ) b)
  have h0 : (b:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [mul_add,mul_left_comm (b:ℚ) (8/35),← mul_assoc (b:ℚ) (b:ℚ)⁻¹,mul_inv_cancel₀ h0,one_mul] at hv
  linarith [early_bound r hr]

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G}

theorem marked_charge (P : IsPartition H g) (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (hn : 0 < n) (hrate : rate n = 8/35) (hd : Nat.card G ∣ n)
    (hb : b*210^5 ∣ n) (hp : 0 < b) (hc : ∀ i, Mark (H i) → b ∣ (H i).index) :
    let S := univ.filter fun i => Mark (H i)
    density (theta n) (indices H S) id ≤ (36/125:ℚ) / b + 6/35 * mass H S := by
  intro S
  let D := indices H S
  rcases S.eq_empty_or_nonempty with h0 | h
  · simp [indices,h0,density,avg_const,flag,mass]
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
  have hm : 7 * ((H i).index:ℚ)⁻¹ ≤ mass H S := mark_mass P hG (mem_filter.mp hi).2
  have hm' := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℚ) b)
  rw [hr,Nat.cast_mul,mul_inv, mul_left_comm (b:ℚ) 7,← mul_assoc (b:ℚ) (b:ℚ)⁻¹,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'),one_mul] at hm'
  refine hu.trans ?_
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp : (0:ℚ) < b)
  rw [mul_add,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  linarith

end HerzogSchonheim.Exponents
