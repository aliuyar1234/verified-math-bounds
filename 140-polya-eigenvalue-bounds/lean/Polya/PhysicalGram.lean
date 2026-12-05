import Polya.LocalFourier

noncomputable section
namespace Polya
open Finset
open scoped ComplexConjugate

namespace EigenfunctionRealization
variable {n k : ℕ} {d : DirichletFourierData n k} {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G)

private theorem synth_norm (ξ : Frequency n) : ‖s.synth (d.z ξ)‖^2 = d.f ξ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), synth, s.orthonormal.inner_sum, d.f_eq]
  simp [Complex.conj_mul',← Complex.ofReal_pow]

private theorem synth_wave (ξ : Frequency n) :
    inner ℂ (s.synth (d.z ξ)) (s.wave ξ) = (d.f ξ:ℂ) := by
  simp [synth,sum_inner,inner_smul_left,s.coefficient,Complex.conj_mul',d.f_eq]

private def totalDerivative (ξ : Frequency n) :=
  ∑ j, (ξ j:ℂ) • s.derivColumn j (d.z ξ)

private theorem deriv_wave (ξ : Frequency n) : inner ℂ (s.totalDerivative ξ) (s.wave ξ) =
    ((‖ξ‖^2*d.f ξ:ℝ):ℂ) := by
  simp only [totalDerivative,sum_inner,inner_smul_left,s.plane_gradient,s.synth_wave]
  rw [EuclideanSpace.real_norm_sq_eq]
  push_cast
  simp [Finset.sum_mul,sq,mul_assoc]

private theorem deriv_pairing (ξ : Frequency n) :
    (inner ℂ (s.synth (d.z ξ)) (s.totalDerivative ξ)).re = d.flux ξ := by
  simp only [totalDerivative,inner_sum,inner_smul_right,s.compressed_current,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,DirichletFourierData.flux,DirichletFourierData.current]

private theorem deriv_energy (ξ : Frequency n) :
    ‖s.totalDerivative ξ‖^2 ≤ ‖ξ‖^2*d.energyMoment 1 ξ := by
  have hh := norm_sum_sq (fun j => (ξ j:ℂ)) (fun j => s.derivColumn j (d.z ξ))
  simpa [totalDerivative,s.synth_energy,DirichletFourierData.energyMoment,
    EuclideanSpace.real_norm_sq_eq] using hh

include s in
/-- Weak differentiation against the plane wave and Bessel on the actual
Hilbert-space vectors imply the scalar occupation constraints. -/
theorem pointwise (ξ : Frequency n) : R1.Occupation ‖ξ‖ (d.f ξ) (d.p ξ) (d.E ξ) := by
  have f0 := d.f_nonneg ξ
  have f1 : d.f ξ ≤ 1 := d.f_eq ξ ▸ s.occupation_le_one ξ
  have e0 : 0 ≤ d.energyMoment 1 ξ := sum_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (d.coords.xpos _) _) (sq_nonneg _)
  have e1 : d.energyMoment 1 ξ ≤ d.f ξ := by
    rw [d.f_eq]
    apply Finset.sum_le_sum
    intro i _
    simpa using mul_le_mul_of_nonneg_right (d.coords.xle i) (sq_nonneg ‖d.z ξ i‖)
  have E0 : 0 ≤ d.E ξ := div_nonneg e0 f0
  by_cases fz : d.f ξ = 0
  · constructor <;> simp [DirichletFourierData.p,DirichletFourierData.E,fz]
  have fp := lt_of_le_of_ne f0 (Ne.symm fz)
  have E1 : d.E ξ ≤ 1 := (div_le_one fp).mpr e1
  by_cases rz : ‖ξ‖ = 0
  · have pz : d.p ξ = 0 := by simp [DirichletFourierData.p,rz]
    refine ⟨f0,f1,by simpa [pz] using E0,E1,?_⟩
    simpa [rz,pz] using mul_nonneg (sub_nonneg.mpr f1) E0
  let r := ‖ξ‖
  let f := d.f ξ
  let p := d.p ξ
  let E := d.E ξ
  let U := s.synth (d.z ξ)
  let V := s.totalDerivative ξ
  let e := s.wave ξ
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm rz)
  have hu : ‖U‖^2 = f := s.synth_norm ξ
  have hv : ‖V‖^2 ≤ r^2*(f*E) := (d.f_energy ξ).symm ▸ s.deriv_energy ξ
  have cross : (inner ℂ U V).re = r*p*f := (s.deriv_pairing ξ).trans (d.f_current ξ).symm
  have hp2 : p^2 ≤ E := by
    have cs := (Complex.abs_re_le_norm (inner ℂ U V)).trans (norm_inner_le_norm (𝕜 := ℂ) U V)
    rw [cross] at cs
    have hh := pow_le_pow_left₀ (abs_nonneg _) cs 2
    rw [sq_abs,mul_pow ‖U‖,hu] at hh
    apply le_of_mul_le_mul_left (a := r^2*f^2) _ (mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos fp))
    nlinarith only [hh,mul_le_mul_of_nonneg_left hv f0]
  have sqtest (t : ℝ) : 0 ≤ (f-f^2)*(t*t) + (2*r^2*f^2-2*r*p*f)*t +
      (r^2*f*E-r^4*f^2) := by
    have c := norm_inner_le_norm (𝕜 := ℂ) (V-(t:ℂ) • U) e
    have normE : ‖e‖ = 1 := s.unit ξ
    rw [normE,mul_one] at c
    have h := pow_le_pow_left₀ (norm_nonneg _) c 2
    have heU : inner ℂ U e = (f:ℂ) := s.synth_wave ξ
    have heV : inner ℂ V e = ((r^2*f:ℝ):ℂ) := s.deriv_wave ξ
    have rev : (inner ℂ V U).re = r*p*f := (inner_re_symm (𝕜 := ℂ) V U).trans cross
    rw [inner_sub_left,inner_smul_left,heU,heV,Complex.conj_ofReal,← Complex.ofReal_mul,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_sub_sq (𝕜 := ℂ),
      inner_smul_right,norm_smul,mul_pow,hu] at h
    simp [rev,Real.norm_eq_abs,sq_abs] at h
    nlinarith only [h,hv]
  have disc := discrim_le_zero sqtest
  unfold discrim at disc
  refine ⟨f0,f1,hp2,E1,?_⟩
  change f*(r-p)^2 ≤ (1-f)*(E-p^2)
  apply le_of_mul_le_mul_left (a := 4*r^2*f^2) _ (by positivity)
  linear_combination disc

end EigenfunctionRealization
end Polya
