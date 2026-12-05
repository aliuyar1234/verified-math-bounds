import Polya.Legendre
import Polya.ModalBasis

noncomputable section
namespace Polya.Legendre
open Finset Polynomial GramReplay

set_option maxHeartbeats 6000000 in
/-- The arithmetic coefficient function checked against the concrete
matrix rows gives the monomial expansion at all degrees in the hierarchy. -/
theorem canonical_monomial (n : ℕ) (hn : n≤12) (x : ℝ) :
    ∑ i ∈ Finset.range (n+1), (modeCoeff n i:ℝ)*(mode i).eval x = x^n := by
  interval_cases n <;> norm_num [Finset.sum_range_succ,modeCoeff,Nat.factorial,mode] <;> ring

theorem canonical_tensor {a b : ℕ} (ha : a≤12) (hb : b≤12) (x y : ℝ) :
    ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1),
      (modeCoeff a i:ℝ)*(modeCoeff b j:ℝ)*(mode i).eval x*(mode j).eval y = x^a*y^b := by
  rw [← canonical_monomial a ha x,← canonical_monomial b hb y,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Polya.Legendre

