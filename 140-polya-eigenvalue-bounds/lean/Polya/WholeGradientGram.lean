import Polya.GradientCompression

noncomputable section
namespace Polya
open Finset Matrix
open scoped ComplexConjugate

/-- Pairings of gradient columns with all embedded scalar inputs. The
first identity is the energy inner product. The second drops the
whole-space projection when paired with a zero-extended gradient. -/
structure WholeGradient {n k : ℕ} {d : DirichletFourierData n k} {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G)
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  L : G →ₗᵢ[ℂ] F
  column : Fin n × Fin k → F
  energy : ∀ i j, inner ℂ (column i) (column j) =
    if i=j then (d.coords.x i.2:ℂ) else 0
  projected_pair : ∀ v j, inner ℂ (column j) (L v) = inner ℂ (s.gradient j.1 j.2) v

namespace WholeGradient
variable {n k : ℕ} {d : DirichletFourierData n k} {G F : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : EigenfunctionRealization d G} (g : WholeGradient s F)

private theorem mixed (v : G) (c : Fin n × Fin k → ℂ) :
    inner ℂ (∑ i, c i • g.column i) (g.L v) =
      ∑ i, conj (c i)*inner ℂ (s.gradient i.1 i.2) v := by
  simp [sum_inner,inner_smul_left,g.projected_pair]

private theorem column_norm (c : Fin n × Fin k → ℂ) :
    ‖∑ i, c i • g.column i‖^2 = ∑ i, d.coords.x i.2 * ‖c i‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,g.energy]
  classical
  simp [mul_ite,← mul_assoc,Complex.conj_mul',Complex.mul_conj',← Complex.ofReal_pow,mul_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

include g in
/-- Every mixed whole-space Gram test is positive. Both v and the stacked
coefficients are arbitrary. In particular v may contain the additional
Bz column retained by the stronger local certificate. -/
theorem whole_gradient_gram (v : G) (c : Fin n × Fin k → ℂ) :
    0 ≤ ‖v‖^2+2*(∑ i, conj (c i)*inner ℂ (s.gradient i.1 i.2) v).re+
      ∑ i, d.coords.x i.2*‖c i‖^2 := by
  have h := sq_nonneg ‖(∑ i, c i • g.column i)+g.L v‖
  rw [norm_add_sq (𝕜:=ℂ),g.column_norm,g.mixed,g.L.norm_map] at h
  change 0 ≤ _ + 2*(∑ i, conj (c i)*inner ℂ (s.gradient i.1 i.2) v).re + _ at h
  linarith

private def synthIsometry : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] G where
  toFun w := s.synth (WithLp.ofLp w)
  map_add' u v := by simp [EigenfunctionRealization.synth,add_smul,Finset.sum_add_distrib]
  map_smul' c w := by simp [EigenfunctionRealization.synth,Finset.smul_sum,smul_smul]
  norm_map' w := by
    have e : ‖s.synth (WithLp.ofLp w)‖^2 = ‖w‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜:=ℂ),EigenfunctionRealization.synth,s.orthonormal.inner_sum,
        EuclideanSpace.norm_sq_eq]
      simp [Complex.conj_mul',← Complex.ofReal_pow]
    change ‖s.synth (WithLp.ofLp w)‖=‖w‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

/-- Restricting the full plane-wave/gradient realization to the low
eigenspace gives exactly the weighted compression used in the operator
inequality. No spectral gap below the cutoff is required. -/
def compression : GradientPairing d F where
  embed := g.L.comp (synthIsometry (s:=s))
  column := g.column
  inner_columns := g.energy
  paired w ji := by
    change inner ℂ (g.column ji) (g.L (s.synth w)) = _
    rw [g.projected_pair]
    simp only [EigenfunctionRealization.synth,inner_sum,inner_smul_right,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    have pair := inner_conj_symm (𝕜:=ℂ) (s.gradient ji.1 ji.2) (s.u i)
    rw [s.compression] at pair
    rw [←pair]
    have eq := (d.hermitian ji.1).apply ji.2 i
    change conj (d.A ji.1 i ji.2) = _ at eq
    rw [eq,mul_comm]

include g in
theorem dirichlet_B_squared (w : Fin k → ℂ) :
    ∑ i, ‖((∑ j, (d.A j)^2) *ᵥ w) i‖^2 ≤
      ∑ j, ∑ i, d.coords.x i*‖(d.A j *ᵥ w) i‖^2 := g.compression.physical_B_squared w

end WholeGradient
end Polya

