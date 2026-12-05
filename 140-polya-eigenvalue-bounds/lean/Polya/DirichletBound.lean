import Polya.PhysicalGram
import Polya.FrequencyIntegral
import Polya.R1Coefficient

noncomputable section
namespace Polya
open Finset MeasureTheory
namespace DirichletFourierData

variable {n k : ℕ} (d : DirichletFourierData n k)

/-- Lower integrand obtained by retaining the signed current and replacing
two local squares by their exact spectral upper moments. -/
def lowerIntegrand (z : R1.Trial) (ξ : Frequency n) :=
  (z.A:ℝ)*d.f ξ-(z.K:ℝ)*(‖ξ‖^2*d.f ξ)-(z.U0:ℝ)*d.energyMoment 1 ξ-
    (z.U2:ℝ)*(‖ξ‖^2*d.energyMoment 1 ξ)-(z.d:ℝ)*d.energyMoment 2 ξ-
    (z.b:ℝ)*d.compressedEnergy ξ-(z.h:ℝ)*d.flux ξ

theorem lower_le_score (z : R1.Trial) (hb : 0 ≤ z.b) (hd : 0 ≤ z.d) (ξ : Frequency n) :
    d.lowerIntegrand z ξ ≤ R1.score z ‖ξ‖ (d.f ξ) (d.p ξ) (d.E ξ) := by
  unfold lowerIntegrand R1.score R1.objective
  have he := d.f_energy ξ
  have hp := d.f_current ξ
  linear_combination mul_le_mul_of_nonneg_left (d.variance_bound ξ) (show (0:ℝ) ≤ z.d by exact_mod_cast hd) +
    mul_le_mul_of_nonneg_left (d.projected_current_variance ξ) (show (0:ℝ) ≤ z.b by exact_mod_cast hb) +
    ((z.U0:ℝ)+(z.U2:ℝ)*‖ξ‖^2)*he + (z.h:ℝ)*hp

theorem currentInt : Integrable d.flux :=
  integrable_finsetSum _ (fun j _ => by simpa [current] using (d.signed_current_integrable j).re)

theorem projectedInt : Integrable d.compressedEnergy :=
  d.re_quadratic_integrable _

theorem projected_total :
    (∫ ξ, d.compressedEnergy ξ) = d.κ*d.coords.K (fun _ _ => 1) := by
  let B := ∑ j, d.A j^2
  have hi : Integrable (fun ξ => fourierQuadratic B (d.z ξ)) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (d.mass_integrable j i).const_mul _))
  have h := (integral_re hi).trans (congrArg Complex.re (d.mass_quadratic B))
  have hb : B.trace.re = d.coords.K (fun _ _ => 1) :=
    Polya.tr_B d.coords d.A d.hermitian d.coordinate_pairing
  have h' : (∫ ξ, d.compressedEnergy ξ) = d.κ*B.trace.re := by simpa [compressedEnergy,B] using h
  rwa [hb] at h'

theorem lower_integrable (z : R1.Trial) : Integrable (d.lowerIntegrand z) :=
  (((((((d.energyMoment_integrable 0).const_mul _).sub ((d.kineticMoment_integrable 0).const_mul _)).sub
    ((d.energyMoment_integrable 1).const_mul _)).sub ((d.kineticMoment_integrable 1).const_mul _)).sub
    ((d.energyMoment_integrable 2).const_mul _)).sub (d.projectedInt.const_mul _)).sub (d.currentInt.const_mul _)

private theorem spectral_budget (z : R1.Trial) (hn : z.n=n) (hg : 0 ≤ z.g) :
    ((z.a:ℝ)-1)*d.κ*k ≤ ∫ ξ, d.lowerIntegrand z ξ := by
  have i0 := (d.energyMoment_integrable 0).const_mul (z.A:ℝ)
  have i1 := (d.kineticMoment_integrable 0).const_mul (z.K:ℝ)
  have i2 := (d.energyMoment_integrable 1).const_mul (z.U0:ℝ)
  have i3 := (d.kineticMoment_integrable 1).const_mul (z.U2:ℝ)
  have i4 := (d.energyMoment_integrable 2).const_mul (z.d:ℝ)
  have i5 := d.projectedInt.const_mul (z.b:ℝ)
  have i6 := d.currentInt.const_mul (z.h:ℝ)
  unfold lowerIntegrand
  erw [integral_sub (((((i0.sub i1).sub i2).sub i3).sub i4).sub i5) i6,
    integral_sub ((((i0.sub i1).sub i2).sub i3).sub i4) i5,
    integral_sub (((i0.sub i1).sub i2).sub i3) i4,integral_sub ((i0.sub i1).sub i2) i3,
    integral_sub (i0.sub i1) i2,integral_sub i0 i1]
  simp only [integral_const_mul,f,d.energyMoment_integral,d.kineticMoment_integral,
    show (∫ ξ, d.flux ξ) = ∫ ξ, d.compressedEnergy ξ from d.trace_current_link,
    d.projected_total,Nat.reduceAdd,pow_zero,pow_one]
  let m₁ := d.coords.m (fun x => x)
  let m₂ := d.coords.m (fun x => x^2)
  let B := d.coords.K (fun _ _ => 1)
  have one : d.coords.m (fun _ => 1) = k := by simp [Coordinates.m]
  have gap := d.coords.two_trB_le
  have hsq :=  (d.coords.corrected_yang 0).1.trans (d.coords.corrected_yang 0).2
  have h₁ : d.coords.m (fun x => 1-x) = k-m₁ := by simp [m₁,Coordinates.m,Finset.sum_sub_distrib]
  have h₂ : d.coords.m (fun x => (1-x)^2) = k-2*m₁+m₂ := by
    simp [Coordinates.m,m₁,m₂,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  have h₃ : d.coords.m (fun x => x*(1-x)) = m₁-m₂ := by
    simp [Coordinates.m,m₁,m₂,mul_sub,sq,Finset.sum_sub_distrib]
  rw [h₁,d.dimension_eq] at gap
  simp only [pow_zero,one_mul,zero_add,pow_one,h₂,h₃,d.dimension_eq] at hsq
  have pos : 0 < d.κ := by rw [d.normalization]; exact div_pos (by positivity) d.positive_volume
  have nd : (0:ℝ) < n := by exact_mod_cast d.dimension_pos
  have gz : (0:ℝ) ≤ z.g := by exact_mod_cast hg
  rw [one]
  change ((z.a:ℝ)-1)*d.κ*k ≤ _*(d.κ*k)-_*(d.κ*m₁)-_*(d.κ*m₁)-_*(d.κ*m₂)-
    _*(d.κ*m₂)-_*(d.κ*B)-_*(d.κ*B)
  simp only [R1.Trial.A,R1.Trial.K,R1.Trial.U0,R1.Trial.U2,R1.Trial.h,hn]
  push_cast
  apply le_of_mul_le_mul_left (a := (n:ℝ)) _ nd
  field_simp [nd.ne']
  change 2*B ≤ (n:ℝ)*((k:ℝ)-m₁) at gap
  nlinarith only [gap,mul_nonpos_of_nonneg_of_nonpos gz hsq]

/-- Dimensionless mass after dilation by the k-th Dirichlet frequency. -/
def normalizedMass := d.κ*k / volume.real (Metric.ball (0 : Frequency n) 1)

end DirichletFourierData

/-- Weyl-ratio certificate for every Hilbert-space realization of the
standard Dirichlet identities in the input record. -/
theorem dirichlet_coefficient {z : R1.Trial} {R c : ℚ} {t k : ℕ}
    (hz : z.cutoffOK R = true) (cover : R1.Cover z 0 R t)
    (hc : 0 ≤ c) (hpow : c^z.n*((t:ℚ)/10^18)^2 ≤ (z.a-1)^2)
    (d : DirichletFourierData z.n k) {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (s : EigenfunctionRealization d G) :
    (c:ℝ) ≤ d.normalizedMass ^ (-(2:ℝ)/z.n) := by
  have h := hz
  simp only [R1.Trial.cutoffOK,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hn,ha⟩,hb⟩,hg⟩,hd⟩,_⟩,_⟩,_⟩ := h
  have bd := R1.frequency_integral_mono hz cover d.f d.p d.E s.pointwise (d.lowerIntegrand z)
    (d.lower_integrable z) (d.lower_le_score z hb.le hd.le)
  let ω := volume.real (Metric.ball (0 : Frequency z.n) 1)
  have ωpos : 0 < ω := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have kpos : 0 < d.κ := by rw [d.normalization]; exact div_pos (by positivity) d.positive_volume
  have Mpos : 0 < d.normalizedMass := div_pos (mul_pos kpos (by exact_mod_cast d.index_pos)) ωpos
  have apos : 0 < (z.a:ℝ)-1 := sub_pos.mpr (by exact_mod_cast ha)
  have budget := (d.spectral_budget z rfl hg).trans bd
  have mb : d.normalizedMass ≤ ((t:ℝ)/10^18)/((z.a:ℝ)-1) := by
    apply (le_div_iff₀ apos).mpr
    change d.κ*k/ω*((z.a:ℝ)-1) ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ ωpos]
    linarith
  apply Shell.coefficient_of_mass_bound hn Mpos mb
  refine ⟨by exact_mod_cast hc,?_⟩
  have hh := (Rat.cast_le (K := ℝ)).mpr hpow
  push_cast at hh
  rw [div_pow,mul_div_assoc',div_le_iff₀ (sq_pos_of_pos apos)]
  simpa using hh

end Polya
