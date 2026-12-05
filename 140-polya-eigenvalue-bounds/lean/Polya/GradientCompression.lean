import Polya.OperatorRealization

noncomputable section
namespace Polya
open Finset Matrix
open scoped ComplexConjugate

/-- Pairings of the whole-space gradient isometry with the Dirichlet
gradient columns, before normalization of the latter. -/
structure GradientPairing {n k : ℕ} (d : DirichletFourierData n k)
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  embed : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] F
  column : Fin n × Fin k → F
  inner_columns : ∀ i j, inner ℂ (column i) (column j) =
    if i=j then (d.coords.x i.2:ℂ) else 0
  paired : ∀ (w : Fin k → ℂ) i, inner ℂ (column i) (embed (WithLp.toLp 2 w)) = (d.A i.1 *ᵥ w) i.2

namespace GradientPairing
variable {n k : ℕ} {d : DirichletFourierData n k} {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] (g : GradientPairing d F)

include g in
theorem inverse_compression (w : Fin k → ℂ) :
    ∑ j, ∑ i, ‖(d.A j *ᵥ w) i‖^2/d.coords.x i ≤ ∑ i, ‖w i‖^2 := by
  let v := fun i : Fin n × Fin k => ((Real.sqrt (d.coords.x i.2))⁻¹:ℂ) • g.column i
  have pos (i : Fin k) := d.eigen_pos i
  have ortho : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    simp only [v,inner_smul_left,inner_smul_right,g.inner_columns]
    by_cases h : i=j
    · subst j
      simp only [if_true,← Complex.ofReal_inv,Complex.conj_ofReal,← Complex.ofReal_mul]
      have h := Real.sq_sqrt (pos i.2).le
      push_cast
      rw [show (d.coords.x i.2:ℂ) = (Real.sqrt (d.coords.x i.2):ℂ)^2 by exact_mod_cast h.symm]
      have hn : (Real.sqrt (d.coords.x i.2):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (pos i.2)).ne'
      field_simp [hn]
    · simp [h]
  have h := ortho.sum_inner_products_le (s:=Finset.univ) (g.embed (WithLp.toLp 2 w))
  rw [g.embed.norm_map,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type] at h
  have eq (j i) : ‖inner ℂ (v (j,i)) (g.embed (WithLp.toLp 2 w))‖^2 = ‖(d.A j *ᵥ w) i‖^2/d.coords.x i := by
    simp only [v,inner_smul_left,g.paired,norm_mul,mul_pow]
    simp [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (pos i).le,div_eq_mul_inv,mul_comm]
  simpa only [eq] using h

include g in
theorem physical_B_squared (w : Fin k → ℂ) :
    ∑ i, ‖((∑ j, (d.A j)^2) *ᵥ w) i‖^2 ≤
      ∑ j, ∑ i, d.coords.x i*‖(d.A j *ᵥ w) i‖^2 :=
  matrix_B_squared d.A d.hermitian d.coords.x d.eigen_pos g.inverse_compression w

end GradientPairing
end Polya

