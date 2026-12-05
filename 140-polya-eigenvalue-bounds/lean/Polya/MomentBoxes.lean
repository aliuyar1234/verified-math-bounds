import Polya.Hausdorff
import Polya.Legendre

noncomputable section
namespace Polya
open Finset Set Matrix

theorem spectral_test_bound {I : Type*} [Fintype I] (x z : I → ℝ) (q : ℝ → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hz : ∀ i, 0≤z i) (hq : ∀ t ∈ Set.Icc (0:ℝ) 1, |q t|≤1) :
    |∑ i, q (x i)*z i| ≤ ∑ i, z i := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (hz i)]
  simpa using mul_le_mul_of_nonneg_right (hq _ (hx i)) (hz i)

theorem local_mode_bound {n k : ℕ} (d : DirichletFourierData n k) (ξ : Frequency n)
    (j : ℕ) (hj : j≤12) :
    |∑ i, (Legendre.mode j).eval (d.coords.x i)*‖d.z ξ i‖^2|≤d.f ξ := by
  rw [d.f_eq]
  exact spectral_test_bound _ _ _ (fun i=>⟨d.coords.xpos _,d.coords.xle _⟩) (fun _=>sq_nonneg _)
    (fun _ h=>Legendre.mode_bounded j hj h)

namespace EigenfunctionRealization
variable {n k : ℕ} {d : DirichletFourierData n k} {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G)

include s in
theorem transition_mode_bound (a b : ℕ) (ha : a≤12) (hb : b≤12) :
    |d.coords.K (fun x y=>(Legendre.mode a).eval x*(Legendre.mode b).eval y)| ≤ k := by
  unfold Coordinates.K
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, ∑ l, d.coords.weight i l := by
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs ..).trans
      apply Finset.sum_le_sum
      intro l _
      have hw : 0≤d.coords.weight i l :=
        div_nonneg (mul_nonneg (sq_nonneg _) (d.coords.lowPos _ _)) (by norm_num)
      rw [abs_mul,abs_of_nonneg hw,abs_mul]
      have h := mul_le_mul (Legendre.mode_bounded a ha ⟨d.coords.xpos i,d.coords.xle i⟩)
        (Legendre.mode_bounded b hb ⟨d.coords.xpos l,d.coords.xle l⟩) (abs_nonneg _) zero_le_one
      simpa using mul_le_mul_of_nonneg_right h hw
    _ ≤ ∑ _ : Fin k, (1:ℝ) :=
      Finset.sum_le_sum fun i _=>(s.transition_marginal i).trans (d.coords.xle i)
    _ = _ := by simp

end EigenfunctionRealization
end Polya

