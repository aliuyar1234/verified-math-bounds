import Polya.OperatorRealization
import Polya.Coordinates

noncomputable section
namespace Polya
open Finset Matrix

namespace Coordinates
variable {I J : Type*} [Fintype I] (d : Coordinates I J)

theorem K_weighted_square (Q : ℝ → ℝ → ℝ) (e a f b : ℕ) :
    0 ≤ d.K (fun x y => Q x y^2*x^e*(1-x)^a*y^f*(1-y)^b) := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro l _
  apply mul_nonneg _ (div_nonneg (mul_nonneg (sq_nonneg _) (d.lowPos i l)) (by norm_num))
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (d.xpos _) _))
    (pow_nonneg (sub_nonneg.mpr (d.xle _)) _)) (pow_nonneg (d.xpos _) _))
    (pow_nonneg (sub_nonneg.mpr (d.xle _)) _)

theorem positive_marginal_tests (Q : ℝ → ℝ) (a b : ℕ) :
    let w := fun x => (Q x)^2*x^a*(1-x)^b
    0 ≤ d.m w ∧ 0 ≤ d.T w ∧ 0 ≤ d.U w := by
  let w := fun x => (Q x)^2*x^a*(1-x)^b
  have hw (x : ℝ) (hx : 0≤x) (h1 : x≤1) : 0≤w x :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hx _)) (pow_nonneg (sub_nonneg.mpr h1) _)
  exact ⟨sum_nonneg fun i _=>hw _ (d.xpos i) (d.xle i), d.T_nonneg w hw, d.U_nonneg w hw⟩

end Coordinates

namespace EigenfunctionRealization
variable {n k : ℕ} {d : DirichletFourierData n k} {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G)

include s in
theorem transition_marginal (i : Fin k) : ∑ l, d.coords.weight i l ≤ d.coords.x i := by
  have h := s.compressed_le_energy (Pi.single i (1:ℂ))
  simp only [Matrix.mulVec_single_one,Pi.single_apply] at h
  simp [apply_ite] at h
  simp_rw [d.coordinate_pairing]
  rwa [Finset.sum_comm]

include s in
theorem energy_dominates_marginal (w : ℝ → ℝ) (hw : ∀ i, 0≤w (d.coords.x i)) :
    0 ≤ d.coords.m (fun x=>w x*x) - d.coords.K (fun x _=>w x) := by
  rw [sub_nonneg]
  unfold Coordinates.m Coordinates.K
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (s.transition_marginal i) (hw i)

end EigenfunctionRealization
end Polya

