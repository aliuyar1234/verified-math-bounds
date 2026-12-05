import Polya.Coordinates
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian

noncomputable section
namespace Polya
open Finset Matrix
open scoped ComplexConjugate

variable {I J : Type*} [Fintype I] [DecidableEq I] (d : Coordinates I J)
    {n : ℕ} (A : Fin n → Matrix I I ℂ)

def energyMatrix := Matrix.diagonal (fun i => (d.x i : ℂ))
def momentumSquare := ∑ j, A j ^ 2

variable (ha : ∀ j, (A j).IsHermitian)
    (hp : ∀ i l, d.weight i l = ∑ j, ‖A j l i‖^2)

include ha hp

private theorem diag_B (i : I) :
    momentumSquare A i i = ((∑ l, d.weight i l : ℝ):ℂ) := by
  unfold momentumSquare
  rw [Matrix.sum_apply]
  simp only [sq,Matrix.mul_apply]
  rw [Finset.sum_comm]
  push_cast
  apply Finset.sum_congr rfl
  intro l _
  rw [hp]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [← (ha j).apply i l]
  exact Complex.conj_mul' _

theorem tr_B :
    (momentumSquare A).trace.re = d.K (fun _ _ => 1) := by
  simp [Matrix.trace,Coordinates.K,diag_B d A ha hp]

theorem tr_HB :
    (energyMatrix d * momentumSquare A).trace.re = d.K (fun x _ => x) := by
  simp [Matrix.trace,energyMatrix,Matrix.diagonal_mul,diag_B d A ha hp,Coordinates.K,Finset.mul_sum]

theorem two_trB_le :
    2*(momentumSquare A).trace.re ≤ d.dim * (1-energyMatrix d).trace.re := by
  rw [tr_B d A ha hp]
  simpa [Coordinates.m,Matrix.trace,energyMatrix,Matrix.one_apply] using d.two_trB_le

theorem weighted_trHB_upper :
    4*(energyMatrix d * momentumSquare A).trace.re-2*(momentumSquare A).trace.re ≤
      d.dim*(energyMatrix d-(energyMatrix d)^2).trace.re := by
  rw [tr_B d A ha hp,tr_HB d A ha hp]
  simpa [Coordinates.m,Matrix.trace,energyMatrix,sq,Matrix.diagonal_mul, mul_sub,
    Finset.sum_sub_distrib] using d.weighted_trHB_upper

theorem weighted_trHB_lower :
    4*(momentumSquare A).trace.re-4*(energyMatrix d * momentumSquare A).trace.re ≤
      d.dim*((1-energyMatrix d)^2).trace.re := by
  rw [tr_B d A ha hp,tr_HB d A ha hp]
  have hid : (1-energyMatrix d) =
      Matrix.diagonal (fun i => ((1-d.x i:ℝ):ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h, energyMatrix, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hid]
  simpa [Coordinates.m,Matrix.trace,sq,Matrix.diagonal_mul] using d.weighted_trHB_lower

end Polya
