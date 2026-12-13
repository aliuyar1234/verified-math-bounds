module

public import HerzogSchonheim.Bands
import all HerzogSchonheim.NearPrices

/-! # An image containing the fifth prime below degree fifty-eight -/

public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

set_option maxHeartbeats 30000000

variable (W : Family n p H g)
include W


theorem active_short {i : ι} (hi : (H i).index < 58) (ha : p ∣ (H i).normalCore.index) :
    Price29 n H := by
  have hh := W.large
  have hl := W.prime.dvd_factorial.mp (ha.trans (H i).index_normalCore_dvd_factorial_index)
  apply W.basic
  have hd (d : ℕ) (h : d ∈ indices H univ) : d ∣ n := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact W.order j
  have hu := theta_le_cost (d := id) (S := indices H univ) W.pos W.toFifth.h10 hd
  rw [image_id] at hu
  refine hu.trans ?_
  rcases hl.eq_or_lt with h | h
  · have h' := W.power W.prime (k := 1) (show (H i).index = p^1 by simpa using h.symm)
    refine (cost_cover n (E := {p}) (fun d hd => ?_)).trans ?_
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hd
      exact ⟨_,mem_singleton_self _,h' j⟩
    rw [cost_one W.pos W.toFifth.dvd]
    exact W.toFifth.inv.trans (by decide +kernel)
  have hc : (H i).index < 2*p := by omega
  have missing (k q : ℕ) (hq : q.Prime) (hql : 7 < q) (hqp : q ≠ p) (hqd : q ∣ k)
      (hpk : p ≤ k) : (H i).index < k := by
    by_contra! hki
    have := W.support W.div q hq (hqd.trans (active_interval W.prime ha h hc hpk hki))
    omega
  have hx : (p = 29 ∧ (H i).index = 30) ∨ (p = 31 ∧ (H i).index = 32) ∨
      (p = 41 ∧ (H i).index = 42) ∨ (p = 47 ∧ ((H i).index = 48 ∨
      (H i).index = 49 ∨ (H i).index = 50)) ∨ (p = 53 ∧ (H i).index = 54) := by
    have hp : p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 := (by decide +kernel :
      ∀ p ∈ Ico 29 60, Nat.Prime p → p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59) _
        (mem_Ico.mpr (by omega)) W.prime
    have h31 := missing 31 31 (by decide) (by decide)
    have h33 := missing 33 11 (by decide) (by decide) (by omega) (by decide)
    by_cases h29 : p = 29
    · have := h31 (by omega) (by decide) (by omega)
      omega
    have h38 := missing 38 19 (by decide) (by decide) (by omega) (by decide)
    have h43 := missing 43 43 (by decide) (by decide)
    have h44 := missing 44 11 (by decide) (by decide) (by omega) (by decide)
    have h51 := missing 51 17 (by decide) (by decide) (by omega) (by decide)
    have h55 := missing 55 11 (by decide) (by decide) (by omega) (by decide)
    by_cases h41 : p = 41
    · have := h43 (by omega) (by decide) (by omega)
      omega
    omega
  refine W.part.active_price W.prime ha h hc W.pos W.div ?_
  clear ha
  generalize (H i).index = m at hx ⊢
  rcases hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl | rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨{29,30},by unfold Matches;decide +kernel,by decide +kernel⟩
  · exact ⟨{31,32},by unfold Matches;decide +kernel,by decide +kernel⟩
  · exact ⟨{41,42},by unfold Matches;decide +kernel,by decide +kernel⟩
  · exact ⟨{47,48},by unfold Matches;decide +kernel,by decide +kernel⟩
  · exact ⟨{47,49},by unfold Matches;decide +kernel,by decide +kernel⟩
  · exact ⟨{47,25},by unfold Matches;decide +kernel,by decide +kernel⟩
  exact ⟨{53,54},by unfold Matches;decide +kernel,by decide +kernel⟩

end HerzogSchonheim.Exponents.Family
