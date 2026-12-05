import Polya.OperatorRealization

noncomputable section
namespace Polya
open Finset Matrix
open scoped ComplexConjugate

private theorem shifted_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℝ) (u v : E) :
    ‖(c:ℂ) • u + v‖^2 = c^2*‖u‖^2+2*c*(inner ℂ v u).re+‖v‖^2 := by
  rw [norm_add_sq (𝕜:=ℂ),norm_smul,mul_pow,inner_smul_left,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change _+2*((starRingEnd ℂ (c:ℂ))*inner ℂ u v).re+_ = _
  rw [Complex.conj_ofReal,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h : (inner ℂ u v).re=(inner ℂ v u).re := inner_re_symm (𝕜:=ℂ) u v
  rw [h]; ring

namespace EigenfunctionRealization
variable {n k : ℕ} {d : DirichletFourierData n k} {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G)

include s in
/-- The residual plane-wave/gradient Gram, tested by an arbitrary low
column w and scalar a. Taking w to be a polynomial in H applied to z
gives all the mixed rows of this local positive matrix. -/
theorem residual_matrix (ξ θ : Frequency n) (w : Fin k → ℂ) (a : ℝ) :
    0 ≤ a^2*(∑ j, (θ j)^2)*(1-d.f ξ) +
      2*a*(∑ j, θ j*(ξ j*(inner ℂ (s.synth w) (s.wave ξ)).re-
        ∑ i, (inner ℂ ((d.A j *ᵥ w) i) (d.z ξ i)).re)) +
      ((∑ i, d.coords.x i*‖w i‖^2)-∑ j, ∑ i, ‖(d.A j *ᵥ w) i‖^2) := by
  have row (j : Fin n) (c : ℝ) :
      0 ≤ c^2*(1-d.f ξ)+2*c*(ξ j*(inner ℂ (s.synth w) (s.wave ξ)).re-
        ∑ i, (inner ℂ ((d.A j *ᵥ w) i) (d.z ξ i)).re)+
        (‖s.derivColumn j w‖^2-∑ i, ‖(d.A j *ᵥ w) i‖^2) := by
    have low (i) : inner ℂ (s.u i) (s.derivColumn j w) = (d.A j *ᵥ w) i := by
      simp [derivColumn,inner_sum,inner_smul_right,s.compression,mulVec,dotProduct,mul_comm]
    have h := s.orthonormal.sum_inner_products_le (s:=Finset.univ) ((c:ℂ) • s.wave ξ + s.derivColumn j w)
    simp only [inner_add_right,inner_smul_right,s.coefficient,low] at h
    have sc (i : Fin k) : ‖(c:ℂ)*d.z ξ i+(d.A j *ᵥ w) i‖^2 =
        c^2*‖d.z ξ i‖^2+2*c*(inner ℂ ((d.A j *ᵥ w) i) (d.z ξ i)).re+‖(d.A j *ᵥ w) i‖^2 :=
      shifted_norm c _ _
    simp_rw [sc,Finset.sum_add_distrib,← Finset.mul_sum,← d.f_eq] at h
    rw [shifted_norm,s.unit,s.plane_gradient] at h
    simp only [one_pow,mul_one,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
    linarith
  have h := Finset.sum_nonneg (s:=Finset.univ) (fun j _=>row j (a*θ j))
  simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_pow,mul_assoc (a^2),← Finset.mul_sum] at h
  rw [← s.synth_energy]
  convert h using 1
  simp [Finset.mul_sum,Finset.sum_mul]
  ring_nf
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

end EigenfunctionRealization
end Polya

