import Polya.OperatorInequalities
import Mathlib.LinearAlgebra.Matrix.Hermitian

noncomputable section
namespace Polya
open Matrix Finset

abbrev StackedMatrix {J I : Type*} (A : J → Matrix I I ℂ) : Matrix (J × I) I ℂ :=
  fun ji k => A ji.1 ji.2 k

private theorem stacked_product {J I : Type*} [Fintype I] [Fintype J] [DecidableEq I] (A : J → Matrix I I ℂ)
    (hA : ∀ j, (A j).IsHermitian) :
    (StackedMatrix A).conjTranspose * StackedMatrix A = ∑ j, (A j)^2 := by
  ext i k
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,sq,
    StackedMatrix,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [← Matrix.conjTranspose_apply, (hA j).eq]

/-- Matrix formulation for a family of Hermitian momenta. The premise is
the quadratic form of the inverse-diagonal compression. -/
theorem matrix_B_squared {J I : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : J → Matrix I I ℂ) (hA : ∀ j, (A j).IsHermitian) (energy : I → ℝ)
    (hEnergy : ∀ i, 0 < energy i)
    (hc : ∀ x : I → ℂ, ∑ j, ∑ i, ‖(A j *ᵥ x) i‖^2 / energy i ≤ ∑ i, ‖x i‖^2)
    (x : I → ℂ) :
    ∑ i, ‖((∑ j, (A j)^2) *ᵥ x) i‖^2 ≤
      ∑ j, ∑ i, energy i * ‖(A j *ᵥ x) i‖^2 := by
  let S := StackedMatrix A
  let T := S.toEuclideanLin.toContinuousLinearMap
  have invbound (w : EuclideanSpace ℂ I) :
      ∑ i : J × I, ‖T w i‖^2 / energy i.2 ≤ ‖w‖^2 := by
    rw [Fintype.sum_prod_type,EuclideanSpace.norm_sq_eq]
    exact hc (WithLp.ofLp w)
  have bd := gradient_B_squared T (fun i : J × I => energy i.2) (fun i => hEnergy i.2)
    invbound (WithLp.toLp 2 x)
  have adj : T.adjoint = S.conjTranspose.toEuclideanLin.toContinuousLinearMap := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_toContinuousLinearMap]
  rw [adj,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type] at bd
  change (∑ i, ‖(S.conjTranspose *ᵥ (S *ᵥ x)) i‖^2) ≤ _ at bd
  rw [Matrix.mulVec_mulVec,stacked_product A hA] at bd
  exact bd

end Polya

