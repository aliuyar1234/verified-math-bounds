module

public import HerzogSchonheim.TailTree

/-! # The single exceptional minimum of the marked indices -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {n : ℕ}

set_option maxHeartbeats 5000000 in
theorem eight_charge (hn : 0 < n) (hpad : 210^8 ∣ n)
    {D : Finset ℕ} (hQ : ∀ d ∈ D, ∀ q : ℕ, q.Prime → q ∣ d → q ∈ [2,3,5,7])
    (hd : ∀ d ∈ D, 7*8 ≤ d ∧ ∃ u, d = 7*u ∧ ByList [2,3] u) :
    density (theta n) D id ≤ 2*(6/35-229/1470) + 6/35 * (8:ℚ)⁻¹ := by
  let L := [56,63,70,84,98,105,147]
  have hv : checkList L 1 = true ∧ valueList L 1 ≤ 2*(6/35-229/1470) + 6/35 * (8:ℚ)⁻¹ ∧
      (∀ a ∈ L, a ∣ 210^8) ∧ (∀ r ∈ [2,3], 0 < 7*r ∧ branch L [] [2,3,5,7] 56 5 (7*r) = true) := by
    unfold L
    decide +kernel
  obtain ⟨ht,hc,hL,hr⟩ := hv
  have hs := (theta_scheme hn ((by decide : 10 ∣ 210^8).trans hpad)).1
  refine le_trans ?_ hc
  rw [← theta_table hs L (fun a h => (hL _ h).trans hpad) ht]
  apply avg_mono
  intro x
  apply flag_mono
  rintro ⟨d,h,hx⟩
  obtain ⟨hm,u,hu,r,hr',hh⟩ := hd _ h
  obtain ⟨a,ha,hh'⟩ := branch_sound (n := n) (hr _ hr').1 (hr _ hr').2 (hQ d h) hm
    (by simp) (by omega) (by rw [hu];exact mul_dvd_mul_left 7 hh)
  exact ⟨a,List.mem_toFinset.mpr ha,hh' x hx⟩

end HerzogSchonheim.Exponents
