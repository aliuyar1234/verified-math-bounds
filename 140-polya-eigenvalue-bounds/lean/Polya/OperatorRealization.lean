import Polya.PhysicalVector
import Polya.MatrixProjection

noncomputable section
namespace Polya.EigenfunctionRealization
open Finset Matrix
variable {n k : ℕ} {d : DirichletFourierData n k} {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G)

include s in
/-- Compression of the Dirichlet gradients is dominated by the energy. -/
theorem compressed_le_energy (w : Fin k → ℂ) :
    ∑ j, ∑ i, ‖(d.A j *ᵥ w) i‖^2 ≤ ∑ i, d.coords.x i*‖w i‖^2 := by
  rw [← s.synth_energy]
  apply Finset.sum_le_sum
  intro j _
  have cs := s.orthonormal.sum_inner_products_le (s:=Finset.univ) (s.derivColumn j w)
  simpa [derivColumn,inner_sum,inner_smul_right,s.compression,mulVec,dotProduct,mul_comm] using cs

include s in
theorem physical_radial_cap (ξ : Frequency n) :
    d.f ξ ≤ cap (d.E ξ - d.compressedEnergy ξ/d.f ξ) (‖ξ‖-d.p ξ) := by
  have hf := d.f_nonneg ξ
  have ho := s.pointwise ξ
  have ce := s.compressed_le_energy (d.z ξ)
  rw [← d.compressed_eq] at ce
  have ce' : d.compressedEnergy ξ ≤ d.energyMoment 1 ξ := by
    simpa [DirichletFourierData.energyMoment] using ce
  by_cases hz : d.f ξ = 0
  · have hh : d.compressedEnergy ξ=0 := by
      simp [DirichletFourierData.compressedEnergy,fourierQuadratic,d.z_zero hz]
    simp [hz,hh,cap,DirichletFourierData.E,DirichletFourierData.p]
    split <;> positivity
  have fp := lt_of_le_of_ne hf (Ne.symm hz)
  have he : d.compressedEnergy ξ/d.f ξ ≤ d.E ξ := by
    apply (div_le_iff₀ fp).mpr
    rw [mul_comm,d.f_energy]; exact ce'
  apply radial_gram_cap ho.atMostOne (sub_nonneg.mpr he)
  have v := s.physical_vector_cap ξ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ξ j)
    (fun j => ξ j-d.current j ξ/d.f ξ)
  rw [← EuclideanSpace.real_norm_sq_eq] at hcs
  have eq : ∑ j, ξ j*(ξ j-d.current j ξ/d.f ξ) = ‖ξ‖*(‖ξ‖-d.p ξ) := by
    simp_rw [mul_sub,mul_div_assoc',← sq,Finset.sum_sub_distrib,← Finset.sum_div]
    rw [← EuclideanSpace.real_norm_sq_eq]
    change _ - d.flux ξ/d.f ξ = _
    rw [← d.f_current]; field_simp <;> ring
  rw [eq,mul_pow] at hcs
  by_cases hr : ‖ξ‖=0
  · have p0 : d.p ξ=0 := by simp [DirichletFourierData.p,hr]
    simp [hr,p0]
    exact mul_nonneg (sub_nonneg.mpr ho.atMostOne) (sub_nonneg.mpr he)
  exact (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hcs (sq_pos_of_ne_zero hr)) hf).trans v

end Polya.EigenfunctionRealization

