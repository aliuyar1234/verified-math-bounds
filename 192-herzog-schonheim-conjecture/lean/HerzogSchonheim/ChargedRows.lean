module

public import HerzogSchonheim.EarlyRows
public import HerzogSchonheim.EightCharge
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Charging the marked part of a tail row -/

public section
namespace HerzogSchonheim.Exponents.SevenData
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} (W : SevenData n H g)
include W

theorem charged {R S L : List ℕ} {A : Finset ℕ} {T : ℕ} {c : ℚ}
    (ht : GoodRow R S [] L c) (hc : Charge S A T c) (hex : S = [2,3] → c ≤ 229/1470)
    (hm : ∀ i, 15 ≤ (H i).index)
    (hR : ∀ i, ¬7 ∣ (H i).index → ByList R (H i).index)
    (hS : ∀ i t, (H i).index = 7*t → ByList S t) : MarkPrice n H := by
  let Z := univ.filter (fun i => Mark (H i))
  let D := indices H Z
  have hp := W.row_price ht hm (by simp) hR hS
  have hh : density (theta n) D id ≤ 2*(6/35-c) + 6/35 * mass H Z := by
    rcases Z.eq_empty_or_nonempty with h0 | h
    · simp [D,indices,density,h0,flag,avg_const,mass]
      linarith [hc.1]
    obtain ⟨i,hi,hl⟩ := exists_min_image Z (fun j => (H j).index) h
    obtain ⟨t,he⟩ := (mem_filter.mp hi).2.dvd
    have hu : 0 < t := by have := hm i;omega
    have hβ : 7 * ((H i).index:ℚ)⁻¹ ≤ mass H Z := mark_mass W.part W.min (mem_filter.mp hi).2
    rw [he,Nat.cast_mul,mul_inv,← mul_assoc] at hβ
    norm_num at hβ
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hβ
      (by norm_num : (0:ℚ) ≤ 6/35)) (2*(6/35-c)))
    have hd (d : ℕ) (h : d ∈ D) : d ∣ n ∧ 7*t ≤ d ∧ ∃ u, d = 7*u ∧ ByList S u := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨u,hu⟩ := (mem_filter.mp hj).2.dvd
      exact ⟨(H j).index_dvd_card.trans W.div,he.ge.trans (hl _ hj),u,hu,hS _ _ hu⟩
    by_cases hx : S = [2,3] → t ≠ 8
    · have hh := theta_le_cost (d := id) (S := D) W.pos ((by decide : 10 ∣ 210^8).trans W.pad)
        (fun d h => (hd d h).1)
      rw [image_id] at hh
      exact hh.trans (charge_ordinary W.pos W.pad W.rate_eq hc hu (hS _ _ he) hx hd)
    push Not at hx
    obtain ⟨rfl,rfl⟩ := hx
    have hx8 := hex rfl
    have hv := eight_charge (D := D) W.pos W.pad (by
      intro d h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact W.factors) (fun d h => (hd d h).2)
    exact hv.trans (by norm_num;linarith)
  unfold MarkPrice
  dsimp only
  rw [W.rate_eq]
  unfold D Z at hh
  linarith

end HerzogSchonheim.Exponents.SevenData
