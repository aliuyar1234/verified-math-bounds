import Polya.PhysicalGram
import Polya.GramCaps

noncomputable section
namespace Polya.EigenfunctionRealization
open Finset Matrix
variable {n k : ℕ} {d : DirichletFourierData n k} {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G)

private def low (v : G) := s.synth (fun i => inner ℂ (s.u i) v)

private theorem ortho_low (v w : G) : inner ℂ (s.low v) (w - s.low w) = 0 := by
  have he (i : Fin k) : inner ℂ (s.u i) (w-s.low w)=0 := by
    rw [inner_sub_right,low,synth,s.orthonormal.inner_right_fintype,sub_self]
  change inner ℂ (∑ i, inner ℂ (s.u i) v • s.u i) (w-s.low w)=0
  simp only [sum_inner,inner_smul_left,he,mul_zero,Finset.sum_const_zero]

private theorem residual_energy (v : G) :
    ‖v-s.low v‖^2 = ‖v‖^2-∑ i, ‖inner ℂ (s.u i) v‖^2 := by
  have p := s.ortho_low v v
  rw [inner_sub_right,sub_eq_zero] at p
  have q : (inner ℂ v (s.low v)).re = ‖s.low v‖^2 :=
    (inner_re_symm (𝕜 := ℂ) ..).trans ((congrArg Complex.re p).trans (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm)
  have st : ‖s.low v‖^2 = ∑ i, ‖inner ℂ (s.u i) v‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),low,synth,s.orthonormal.inner_sum]
    simp only [Complex.conj_mul',map_sum,Complex.re_sum,RCLike.re_to_complex,← Complex.ofReal_pow,Complex.ofReal_re]
  change RCLike.re (inner ℂ v (s.low v)) = _ at q
  rw [norm_sub_sq (𝕜 := ℂ),q,st]
  ring

private theorem gradient_coeff (w : Fin k → ℂ) (j i) :
    inner ℂ (s.u i) (s.derivColumn j w) = (d.A j *ᵥ w) i := by
  simp [derivColumn,inner_sum,inner_smul_right,s.compression,mulVec,dotProduct,mul_comm]

include s in
/-- Vector cap before division by the Fourier occupation. This form holds
also when it vanishes. The exact compressed gradient energy is retained. -/
theorem vector_cap_unnormalized (ξ : Frequency n) :
    ∑ j, (d.f ξ*ξ j - d.current j ξ)^2 ≤
      (1-d.f ξ)*(d.energyMoment 1 ξ-d.compressedEnergy ξ) := by
  let e := s.wave ξ
  let v := fun j => s.derivColumn j (d.z ξ)
  have leq : s.low e = s.synth (d.z ξ) := by simp [low,e,s.coefficient]
  have ee : ‖e-s.low e‖^2 = 1-d.f ξ := by
    rw [s.residual_energy]
    simp [e,s.unit,s.coefficient,d.f_eq]
  have pe : inner ℂ (s.synth (d.z ξ)) e = (d.f ξ:ℂ) := by
    simp [e,synth,sum_inner,inner_smul_left,s.coefficient,Complex.conj_mul',d.f_eq]
  have hsum : ∑ j, ‖v j - s.low (v j)‖^2 = d.energyMoment 1 ξ - d.compressedEnergy ξ := by
    simp_rw [s.residual_energy,Finset.sum_sub_distrib]
    simp [v,s.synth_energy,s.gradient_coeff,d.compressed_eq,DirichletFourierData.energyMoment]
  rw [← ee,← hsum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have re : (inner ℂ (v j - s.low (v j)) (e-s.low e)).re =
      d.f ξ*ξ j-d.current j ξ := by
    rw [inner_sub_left,s.ortho_low,sub_zero,inner_sub_right,Complex.sub_re,leq]
    have flip := inner_re_symm (𝕜 := ℂ) (v j) (s.synth (d.z ξ))
    change (inner ℂ (v j) (s.synth (d.z ξ))).re = _ at flip
    rw [flip,s.compressed_current]
    have hh := s.plane_gradient ξ (d.z ξ) j
    change inner ℂ (v j) e = _ * inner ℂ (s.synth (d.z ξ)) e at hh
    rw [pe] at hh
    simp [hh,DirichletFourierData.current,mul_comm]
  have cs := (Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) (v j-s.low (v j)) (e-s.low e))
  have hs := pow_le_pow_left₀ (abs_nonneg _) cs 2
  rw [sq_abs,mul_pow,re] at hs
  simpa only [mul_comm] using hs

include s in
theorem physical_vector_cap (ξ : Frequency n) :
    d.f ξ * ∑ j, (ξ j - d.current j ξ / d.f ξ)^2 ≤
      (1-d.f ξ)*(d.E ξ-d.compressedEnergy ξ/d.f ξ) := by
  by_cases hz : d.f ξ=0
  · simp [hz,DirichletFourierData.E]
  have h := s.vector_cap_unnormalized ξ
  rw [← d.f_energy] at h
  have eq (j) : (d.f ξ*ξ j-d.current j ξ)^2 =
      d.f ξ^2*(ξ j-d.current j ξ/d.f ξ)^2 := by field_simp <;> ring
  simp_rw [eq,← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left (a := d.f ξ) _ (lt_of_le_of_ne (d.f_nonneg _) (Ne.symm hz))
  calc
    _ = d.f ξ^2 * ∑ j, (ξ j-d.current j ξ/d.f ξ)^2 := by ring
    _ ≤ _ := h
    _ = _ := by field_simp <;> ring

end Polya.EigenfunctionRealization

