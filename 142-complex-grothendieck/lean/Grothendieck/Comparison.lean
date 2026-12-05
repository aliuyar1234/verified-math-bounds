import Grothendieck.Gamma
import Grothendieck.Transfer

namespace Grothendieck

def candidate : ℚ := 140457 / 100000

theorem candidate_lt_haagerup : (candidate : ℝ) < haagerupConstant := by
  apply lt_trans _ haagerupConstant_bounds.1
  norm_num [candidate]

/-- A concrete certificate still has to supply the rounding law, its series and its gain. -/
theorem comparison_of_kernel {K : ℂ → ℂ} {lead tail : ℝ} {c : ℕ → ℂ}
    (hK : RoundingKernel K) (hmass : HasSum (fun k => ‖c k‖) tail)
    (hpay : 1 ≤ (candidate : ℝ)*(lead-tail))
    (hseries : ∀ z : ℂ, ‖z‖ ≤ 1 →
      HasSum (fun k => c k * grade (k+1) z) (K z - (lead : ℂ)*z)) :
    IsGrothendieckBound (candidate : ℝ) ∧ complexGrothendieckConstant ≤ candidate ∧
      (candidate : ℝ) < haagerupGamma⁻¹ := by
  have hC : 0 < (candidate : ℝ) := by norm_num [candidate]
  have hg : 0 < lead-tail := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hpay) hC.le
  have hinv : (lead-tail)⁻¹ ≤ (candidate : ℝ) := by
    rw [← one_div, div_le_iff₀ hg]
    exact hpay
  have hbound : IsGrothendieckBound (candidate : ℝ) := by
    intro m n d M u v hu hv S hS hM
    exact (kernel_transfer hK hmass hg hseries m n d M u v hu hv S hS hM).trans
      (mul_le_mul_of_nonneg_right hinv hS)
  exact ⟨hbound, constant_le_of_bound hbound, candidate_lt_haagerup⟩

end Grothendieck
