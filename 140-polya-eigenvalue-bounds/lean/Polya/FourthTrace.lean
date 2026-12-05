import Polya.GradientCompression
import Polya.HigherLinks

noncomputable section
namespace Polya
open Matrix Finset

theorem hermitian_trace_square {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (hB : B.IsHermitian) :
    (B^2).trace.re = ∑ i, ∑ j, ‖B j i‖^2 := by
  simp only [sq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hB.apply i j]
  simpa [sq] using congrArg Complex.re (Complex.conj_mul' (B j i))

namespace GradientPairing
variable {n k : ℕ} {d : DirichletFourierData n k} {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] (g : GradientPairing d F)

include g in
theorem fourth_trace_upper :
    ((momentumSquare d.A)^2).trace.re ≤ d.coords.K (fun x _ => x) := by
  let B := momentumSquare d.A
  have herm : B.IsHermitian := by
    change (∑ j, d.A j^2).IsHermitian
    rw [Matrix.IsHermitian]
    simp [Matrix.conjTranspose_sum,Matrix.conjTranspose_pow, (d.hermitian _).eq]
  rw [hermitian_trace_square B herm]
  have bd (i : Fin k) := g.physical_B_squared (Pi.single i (1:ℂ))
  simp only [Matrix.mulVec_single_one] at bd
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bd i)
  apply sum.trans_eq
  rw [← d.coords.K_swap (fun x _=>x)]
  unfold Coordinates.K
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp [d.coordinate_pairing,Finset.mul_sum]

end GradientPairing
end Polya

