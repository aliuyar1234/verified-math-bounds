import Grothendieck.CellProjection
import Grothendieck.KernelEnergies

open MeasureTheory Complex Set ProbabilityTheory
open scoped Real ComplexConjugate

namespace Grothendieck.Pure

/-- All half-integer moments share the one factor √π. -/
def halfMoment (a : ℕ) : ℚ := (Nat.doubleFactorial (2*a+1) : ℚ)/2^(a+1)

theorem phase_monomial (a b : ℕ) :
    (∫ z, Cell.unitPhase z*(z^a*(conj z)^b) ∂halfGaussian ℂ) =
    if b=a+1 then (((halfMoment a : ℝ)*Real.sqrt π : ℝ):ℂ) else 0 := by
  rw [halfGaussian_integral _ (by have := Cell.unitPhase_measurable; fun_prop)]
  by_cases hab : b=a+1
  · subst b
    rw [ite_eq_left rfl]
    have he (z : ℂ) : Cell.unitPhase z * (z^a*(conj z)^(a+1)) = (‖z‖^(2*a+1):ℝ) := by
      by_cases hz : z=0
      · simp [hz]
      rw [Cell.unitPhase,ite_eq_right hz,phase,pow_succ,
        show z^a*((conj z)^a*conj z)=(z*conj z)^a*conj z by ring,
        Complex.mul_conj']
      push_cast
      field_simp [show (‖z‖:ℂ)≠0 by exact_mod_cast norm_ne_zero_iff.mpr hz]
      rw [show z*((‖z‖:ℂ)^2)^a*conj z = (z*conj z)*((‖z‖:ℂ)^2)^a by ring,Complex.mul_conj']
      ring
    simp_rw [he, mul_assoc]
    rw [integral_const_mul]
    have hh := Complex.integral_rpow_mul_exp_neg_rpow (p:=2) (q:=((2*a+1 : ℕ):ℝ)) (by norm_num)
      (by exact lt_of_lt_of_le (by norm_num : (-2:ℝ)<0) (Nat.cast_nonneg _))
    simp only [Real.rpow_natCast] at hh
    simp only [Real.rpow_two,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hh
    rw [show ((2:ℝ)*a+1+2)/2=a+1+1/2 by ring,Real.Gamma_nat_add_one_add_half] at hh
    simp_rw [← Complex.ofReal_mul,mul_comm (Real.exp _),integral_complex_ofReal]
    rw [hh]
    unfold halfMoment
    push_cast
    field_simp [Real.pi_ne_zero]
  · rw [ite_eq_right hab,← Complex.integral_comp_polarCoord_symm,polarCoord_target]
    let R (r : ℝ) : ℂ := (π:ℂ)⁻¹*(r^(a+b+1)*Real.exp (-(r^2)):ℝ)
    let A (t : ℝ) : ℂ := Complex.exp ((((1:ℤ)+a-b:ℤ):ℂ)*I*t)
    have he (p : ℝ × ℝ) (hp : p∈Ioi (0:ℝ) ×ˢ Ioo (-π) π) :
        p.1 • (((π:ℂ)⁻¹*(Real.exp (-‖Complex.polarCoord.symm p‖^2):ℂ))*
        (Cell.unitPhase (Complex.polarCoord.symm p)*((Complex.polarCoord.symm p)^a*(conj (Complex.polarCoord.symm p))^b))) =
        R p.1*A p.2 := by
      obtain ⟨r,t⟩ := p
      have hr : 0<r := hp.1
      rw [Complex.real_smul,angular_monomial,Harmonic.unitPhase_polar hr,Complex.norm_polarCoord_symm,abs_of_pos hr]
      dsimp [R,A]
      push_cast
      rw [show ((1:ℂ)+a-b)*I*t=t*I+((a:ℂ)-b)*I*t by ring,Complex.exp_add]
      ring
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) he,Measure.volume_eq_prod,setIntegral_prod_mul R A]
    have ht := angular_mode_integral ((1:ℤ)+a-b)
    rw [ite_eq_right (by omega)] at ht
    change _*(∫ t in Ioo (-π) π, A t)=_
    rw [show (∫ t in Ioo (-π) π, A t)=0 from ht,mul_zero]

private theorem monomial_integrable (a b : ℕ) :
    Integrable (fun z : ℂ => z^a*(conj z)^b) (halfGaussian ℂ) := by
  have : IsGaussian (halfGaussian ℂ) := by
    change IsGaussian ((stdGaussian ℂ).map (Real.sqrt (1/2) • ContinuousLinearMap.id ℝ ℂ))
    infer_instance
  have h : Integrable (fun z : ℂ => ‖z‖^(a+b)) (halfGaussian ℂ) :=
    (IsGaussian.memLp_id (halfGaussian ℂ) ((a+b : ℕ) : ENNReal) (by simp)).integrable_norm_pow'
  exact h.mono' (by fun_prop) (ae_of_all _ (fun z => by simp [pow_add]))

private theorem phase_monomial_integrable (a b : ℕ) :
    Integrable (fun z : ℂ => Cell.unitPhase z*(z^a*(conj z)^b)) (halfGaussian ℂ) := by
  apply (monomial_integrable a b).norm.mono' (by have := Cell.unitPhase_measurable; fun_prop)
  exact ae_of_all _ fun z => by simp [Cell.unitPhase_norm]

private theorem half_monomial (a b : ℕ) :
    (∫ z, z^a*(conj z)^b ∂halfGaussian ℂ) = if a=b then (a.factorial:ℂ) else 0 := by
  rw [halfGaussian_integral _ (by fun_prop)]
  simp_rw [mul_assoc, mul_comm (↑(Real.exp _) : ℂ)]
  rw [integral_const_mul,gaussian_mixed_moment]
  split <;> simp [*, Real.pi_ne_zero]

def phaseWick (a b : ℕ) : ℚ := ∑ k ∈ Finset.range (min a b+1),
  (wickWeight a b k : ℚ)*(if b-k=a-k+1 then halfMoment (a-k) else 0)

def plainWick (a b : ℕ) : ℤ := ∑ k ∈ Finset.range (min a b+1),
  wickWeight a b k*(if a-k=b-k then ((a-k).factorial : ℤ) else 0)

theorem phase_wick (a b : ℕ) :
    (∫ z, Cell.unitPhase z*wickPolynomial z a b ∂halfGaussian ℂ) =
    (phaseWick a b : ℂ)*(Real.sqrt π:ℂ) := by
  have he (z : ℂ) : Cell.unitPhase z*wickPolynomial z a b =
      ∑ k ∈ Finset.range (min a b+1), (wickWeight a b k:ℂ)*(Cell.unitPhase z*(z^(a-k)*(conj z)^(b-k))) := by
    rw [wickPolynomial_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => (phase_monomial_integrable _ _).const_mul _)]
  simp_rw [integral_const_mul,phase_monomial]
  simp only [phaseWick,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp [*,mul_assoc]

theorem plain_wick (a b : ℕ) :
    (∫ z, wickPolynomial z a b ∂halfGaussian ℂ) = (plainWick a b:ℂ) := by
  simp_rw [wickPolynomial_sum]
  rw [integral_finsetSum _ (fun k _ => (monomial_integrable _ _).const_mul _)]
  simp_rw [integral_const_mul,half_monomial]
  simp only [plainWick,Int.cast_sum,Int.cast_mul]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp [*]

theorem helper_energy (a b c d : ℕ) :
    projectionEnergy (fun p => Cell.unitPhase p.1) a b c d =
      π * ((phaseWick a b : ℝ)*(plainWick c d : ℝ))^2 := by
  have he (p : ℂ × ℂ) : weightedObservable (fun q => Cell.unitPhase q.1) a b c d p =
      (Cell.unitPhase p.1*wickPolynomial p.1 a b)*wickPolynomial p.2 c d := by
    unfold weightedObservable; ring
  simp_rw [projectionEnergy,he]
  rw [integral_prod_mul (fun z => Cell.unitPhase z*wickPolynomial z a b) (fun z => wickPolynomial z c d),
    phase_wick,plain_wick]
  rw [← Complex.ofReal_ratCast,← Complex.ofReal_intCast,← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ = (Real.sqrt π)^2*((phaseWick a b:ℝ)*(plainWick c d:ℝ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt Real.pi_pos.le]

end Grothendieck.Pure
