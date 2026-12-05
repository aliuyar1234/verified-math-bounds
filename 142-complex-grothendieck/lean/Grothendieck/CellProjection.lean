import Grothendieck.Harmonic
import Grothendieck.RadialMoments
import Grothendieck.PolarMoments
import Grothendieck.RealLaw

open Set MeasureTheory Complex
open scoped Real ComplexConjugate

namespace Grothendieck.Harmonic

noncomputable def cellMode (a b : ℝ) (m : ℤ) (z : ℂ) : ℂ :=
  if ‖z‖ ∈ Ico a b then (Cell.unitPhase z)^m else 0

@[fun_prop] theorem cellMode_measurable (a b : ℝ) (m : ℤ) : Measurable (cellMode a b m) :=
  Measurable.ite (measurable_norm measurableSet_Ico) (by have := Cell.unitPhase_measurable; fun_prop) measurable_const

theorem unitPhase_polar {r : ℝ} (hr : 0<r) (t : ℝ) :
    Cell.unitPhase (Complex.polarCoord.symm (r,t)) = Complex.exp (t*I) := by
  have hn : ‖Complex.polarCoord.symm (r,t)‖=r := by simp [abs_of_pos hr]
  have hne := norm_pos_iff.mp (by rwa [hn] : 0 < ‖Complex.polarCoord.symm (r,t)‖)
  rw [Cell.unitPhase,ite_eq_right hne,phase,hn,Complex.polarCoord_symm_apply,Complex.exp_mul_I]
  simp
  field_simp [hr.ne']

/-- The angular integral vanishes off the matching mode. On the matching
mode only a single one-dimensional Gaussian interval moment remains. -/
theorem cellMode_integral {a b : ℝ} (ha : 0≤a) (hab : a≤b) (m : ℤ) (i j : ℕ) :
    (∫ z, cellMode a b m z * (z^i*(conj z)^j) ∂halfGaussian ℂ) =
      if m+i-j=0 then (2 : ℂ)*(Radial.moment a b (i+j+1) : ℂ) else 0 := by
  rw [halfGaussian_integral _ (by fun_prop),← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  let R (r : ℝ) : ℂ := (π : ℂ)⁻¹*(r^(i+j+1)*Real.exp (-(r^2)) : ℝ)
  let A (t : ℝ) : ℂ := Complex.exp (((m+i-j : ℤ) : ℂ)*I*t)
  have he (p : ℝ × ℝ) (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π) :
      p.1 • (((π : ℂ)⁻¹*(Real.exp (-‖Complex.polarCoord.symm p‖^2) : ℂ)) *
      (cellMode a b m (Complex.polarCoord.symm p) *
        ((Complex.polarCoord.symm p)^i * (conj (Complex.polarCoord.symm p))^j))) =
      (Ico a b).indicator R p.1*A p.2 := by
    obtain ⟨r,t⟩ := p
    have hr : 0<r := hp.1
    have hnorm : ‖Complex.polarCoord.symm (r,t)‖=r := by simp [abs_of_pos hr]
    rw [angular_monomial,cellMode,hnorm,Complex.real_smul]
    by_cases h : r∈Ico a b
    · simp only [h,ite_true,indicator_of_mem,unitPhase_polar hr,← Complex.exp_int_mul]
      dsimp [R,A]
      push_cast
      rw [show ((m:ℂ)+i-j)*I*t=m*(t*I)+((i:ℂ)-j)*I*t by ring,Complex.exp_add]
      ring
    · simp [h]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) he,
    Measure.volume_eq_prod,setIntegral_prod_mul ((Ico a b).indicator R) A,
    Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume)),setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr (show Ico a b ⊆ Ici 0 from fun _ hx => ha.trans hx.1),
    Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume)),← intervalIntegral.integral_of_le hab]
  have hrad : (∫ r in a..b, R r) = (π:ℂ)⁻¹*(Radial.moment a b (i+j+1) : ℂ) := by
    unfold R Radial.moment
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  rw [hrad,angular_mode_integral]
  split
  · field_simp [Real.pi_ne_zero]
  · exact mul_zero _

private theorem cell_monomial_integrable (a b : ℝ) (m : ℤ) (i j : ℕ) :
    Integrable (fun z : ℂ => cellMode a b m z * (z^i*(conj z)^j)) (halfGaussian ℂ) := by
  apply (integrable_const ((max 1 b)^(i+j))).mono' (by fun_prop)
  apply ae_of_all
  intro z
  unfold cellMode
  split
  · rename_i h
    simp only [norm_mul,norm_zpow,Cell.unitPhase_norm,one_zpow,one_mul,norm_pow,Complex.norm_conj,← pow_add]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.2.le.trans (le_max_right _ _)) _
  · simp only [zero_mul,norm_zero]
    exact pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _

theorem cellMode_charge (a b : ℝ) (m : ℤ) (u : Circle) {z : ℂ} (hz : z ≠ 0) :
    cellMode a b m (u*z) = (u:ℂ)^m*cellMode a b m z := by
  have h : Cell.unitPhase (u*z) = u*Cell.unitPhase z := by
    simpa only [Cell.unitPhase,ite_eq_right hz,ite_eq_right (mul_ne_zero (Circle.coe_ne_zero u) hz)]
      using phase_charge u z
  simp only [cellMode,norm_mul,Circle.norm_coe,one_mul,h,mul_zpow]
  split <;> simp

theorem cellMode_wick_integrable (a b : ℝ) (m : ℤ) (i j : ℕ) :
    Integrable (fun z => cellMode a b m z * wickPolynomial z i j) (halfGaussian ℂ) := by
  have he (z : ℂ) : cellMode a b m z * wickPolynomial z i j =
      ∑ k ∈ Finset.range (min i j+1), (wickWeight i j k : ℂ) *
        (cellMode a b m z * (z^(i-k)*(conj z)^(j-k))) := by
    simp only [wickPolynomial_sum, Finset.mul_sum, mul_left_comm]
  simp_rw [he]
  exact integrable_finsetSum _ fun k _ => (cell_monomial_integrable a b m (i-k) (j-k)).const_mul _

noncomputable def wickCell (a b : ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (min i j+1), (2*(wickWeight i j k : ℝ))*
    Radial.moment a b ((i-k)+(j-k)+1)

/-- A signed angular mode paired with a complex Hermite polynomial on one bin. -/
theorem cellMode_wick_integral {a b : ℝ} (ha : 0≤a) (hab : a≤b) (m : ℤ) (i j : ℕ) :
    (∫ z, cellMode a b m z * wickPolynomial z i j ∂halfGaussian ℂ) =
      if m+i-j=0 then (wickCell a b i j : ℂ) else 0 := by
  have he (z : ℂ) : cellMode a b m z * wickPolynomial z i j =
      ∑ k ∈ Finset.range (min i j+1), (wickWeight i j k : ℂ) *
        (cellMode a b m z * (z^(i-k)*(conj z)^(j-k))) := by
    simp only [wickPolynomial_sum,Finset.mul_sum,mul_left_comm]
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => (cell_monomial_integrable a b m (i-k) (j-k)).const_mul _)]
  simp_rw [integral_const_mul,cellMode_integral ha hab]
  have hm (k : ℕ) (hk : k ∈ Finset.range (min i j+1)) :
      m+((i-k:ℕ):ℤ)-((j-k:ℕ):ℤ) = m+i-j := by
    have := Finset.mem_range.mp hk
    omega
  by_cases hh : m+i-j=0
  · rw [ite_eq_left hh]
    simp only [wickCell,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hm k hk,ite_eq_left hh]
    ring
  · rw [ite_eq_right hh]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hm k hk,ite_eq_right hh,mul_zero]

end Grothendieck.Harmonic
