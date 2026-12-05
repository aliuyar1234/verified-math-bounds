import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic

open MeasureTheory Complex Set
open scoped Real ComplexConjugate

namespace Grothendieck

theorem angular_mode_integral (k : ℤ) :
    (∫ t in Ioo (-π) π, Complex.exp ((k : ℂ)*I*t)) =
      if k=0 then (2*π : ℂ) else 0 := by
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
    ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [Real.pi_pos])]
  by_cases hk : k=0
  · subst k; simp; ring
  · rw [ite_eq_right hk, integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hk) I_ne_zero)]
    push_cast
    rw [show (k : ℂ)*I*π = k*((π : ℂ)*I) by ring,
      show (k : ℂ)*I*(-π) = k*(-((π : ℂ)*I)) by ring,
      Complex.exp_int_mul,Complex.exp_int_mul,Complex.exp_pi_mul_I,Complex.exp_neg_pi_mul_I]
    simp

theorem angular_monomial (a b : ℕ) (r t : ℝ) :
    (Complex.polarCoord.symm (r,t))^a * (conj (Complex.polarCoord.symm (r,t)))^b =
      (r : ℂ)^(a+b)*Complex.exp (((a : ℤ)-b : ℤ)*I*t) := by
  have he : Complex.polarCoord.symm (r,t) = (r : ℂ)*Complex.exp (t*I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    simp
  rw [he,map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_pow,mul_pow,← Complex.exp_nat_mul,← Complex.exp_nat_mul,pow_add]
  push_cast
  rw [show ((a:ℂ)-b)*I*t = a*(t*I)+b*(t*(-I)) by ring,Complex.exp_add]
  ring

theorem gaussian_mixed_moment (a b : ℕ) :
    (∫ z : ℂ, z^a*(conj z)^b * (Real.exp (-‖z‖^2) : ℂ)) =
      if a=b then (π : ℂ)*a.factorial else 0 := by
  by_cases h : a=b
  · subst b
    rw [ite_eq_left rfl]
    have he (z : ℂ) : z^a*(conj z)^a * (Real.exp (-‖z‖^2) : ℂ) =
        ((‖z‖^(2*a)*Real.exp (-‖z‖^2) : ℝ) : ℂ) := by
      rw [← mul_pow,Complex.mul_conj',pow_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
    simp_rw [he]
    rw [integral_complex_ofReal]
    have hh := Complex.integral_rpow_mul_exp_neg_rpow (p:=2) (q:=(2*a : ℕ)) (by norm_num) (by exact lt_of_lt_of_le (by norm_num : (-2:ℝ)<0) (Nat.cast_nonneg _))
    simp only [Real.rpow_natCast] at hh
    simp only [Real.rpow_two,Nat.cast_mul,Nat.cast_ofNat] at hh
    rw [show ((2:ℝ)*a+2)/2=(a:ℝ)+1 by ring,Real.Gamma_nat_eq_factorial] at hh
    rw [hh]; push_cast; ring
  · rw [ite_eq_right h,← Complex.integral_comp_polarCoord_symm,_root_.polarCoord_target]
    let R (r : ℝ) : ℂ := r * (r : ℂ)^(a+b) * Real.exp (-|r|^2)
    let A (t : ℝ) := Complex.exp (((a : ℤ)-b : ℤ)*I*t)
    have he (p : ℝ × ℝ) : p.1 • ((Complex.polarCoord.symm p)^a*(conj (Complex.polarCoord.symm p))^b *
        (Real.exp (-‖Complex.polarCoord.symm p‖^2) : ℂ)) = R p.1 * A p.2 := by
      obtain ⟨r,t⟩ := p
      rw [angular_monomial,Complex.norm_polarCoord_symm,Complex.real_smul]
      dsimp [R,A]; ring
    simp_rw [he]
    rw [Measure.volume_eq_prod,setIntegral_prod_mul R A]
    have hh := angular_mode_integral ((a:ℤ)-b)
    rw [ite_eq_right (by omega)] at hh
    change (∫ r in Ioi 0, R r) * (∫ t in Ioo (-π) π, Complex.exp (((a:ℤ)-b:ℤ)*I*t)) = _
    rw [hh,mul_zero]

theorem integrable_gaussian_monomial (a b : ℕ) :
    Integrable (fun z : ℂ => z^a*(conj z)^b * (Real.exp (-‖z‖^2) : ℂ)) := by
  have hi : Integrable (fun z : ℂ => ‖z‖^(a+b)*Real.exp (-‖z‖^2)) := by
    by_contra hn
    have hh := Complex.integral_rpow_mul_exp_neg_rpow (p:=2) (q:=((a+b : ℕ) : ℝ))
      (by norm_num) (by exact lt_of_lt_of_le (by norm_num : (-2:ℝ)<0) (Nat.cast_nonneg _))
    simp only [Real.rpow_natCast, Real.rpow_two] at hh
    rw [integral_undef hn] at hh
    have pos : 0 < (2*π/2)*Real.Gamma (((a+b:ℕ)+2:ℝ)/2) :=
      mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))
    linarith
  apply hi.mono' (by fun_prop)
  exact ae_of_all _ (fun z => by simp only [norm_mul,norm_pow, Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,pow_add]; rfl)

/-- Coefficient of the auxiliary complex Gaussian monomial u^i conjugate(u)^j
in the product of the shifted powers. -/
private noncomputable def shiftFactor (z : ℂ) (a b i j : ℕ) : ℂ :=
  a.choose i * b.choose j * (-1:ℂ)^j * z^(a-i) * (conj z)^(b-j)

noncomputable def wickPolynomial (z : ℂ) (a b : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (a+1), shiftFactor z a b i i * i.factorial

def wickWeight (a b k : ℕ) : ℤ :=
  (a.choose k : ℤ) * b.choose k * (-1)^k * k.factorial

theorem wickPolynomial_sum (z : ℂ) (a b : ℕ) :
    wickPolynomial z a b = ∑ k ∈ Finset.range (min a b + 1),
      (wickWeight a b k : ℂ)*(z^(a-k)*(conj z)^(b-k)) := by
  symm
  unfold wickPolynomial
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
  · intro k hk
    obtain ⟨hl,hh⟩ := Finset.mem_sdiff.mp hk
    have hc := Finset.mem_range.mp hl
    have hg : min a b+1 ≤ k := Nat.le_of_not_gt (fun h => hh (Finset.mem_range.mpr h))
    have hb : b < k := by omega
    simp [shiftFactor,Nat.choose_eq_zero_of_lt hb]
  · intro k _
    simp only [wickWeight,shiftFactor,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_neg,Int.cast_one]
    ring

@[fun_prop] theorem wickPolynomial_continuous (a b : ℕ) :
    Continuous (fun z => wickPolynomial z a b) := by
  unfold wickPolynomial shiftFactor
  fun_prop

theorem wickPolynomial_conj (z : ℂ) (a b : ℕ) :
    conj (wickPolynomial z a b) = wickPolynomial z b a := by
  have large (x y : ℕ) (s : ℂ) : wickPolynomial s x y =
      ∑ i ∈ Finset.range (x+y+1), shiftFactor s x y i i * i.factorial := by
    unfold wickPolynomial
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
    · intro i hi
      have hh := (Finset.mem_sdiff.mp hi).2
      have hx : x < i := by simpa using hh
      simp [shiftFactor,Nat.choose_eq_zero_of_lt hx]
    · intros; rfl
  rw [large,large,Nat.add_comm b a,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [shiftFactor,map_mul,map_pow,map_natCast,map_neg,map_one,starRingEnd_self_apply]
  ring

theorem wickPolynomial_integrable (μ : Measure ℂ)
    (hi : ∀ k : ℕ, Integrable (fun z : ℂ => ‖z‖^k) μ) (a b : ℕ) :
    Integrable (fun z => wickPolynomial z a b) μ := by
  apply integrable_finsetSum
  intro i _
  have hm : Integrable (fun z : ℂ => z^(a-i)*(conj z)^(b-i)) μ := by
    apply (hi (a-i+(b-i))).mono' (by fun_prop)
    exact ae_of_all _ (fun z => by simp [pow_add])
  convert! (hm.const_mul (((a.choose i : ℂ)*(b.choose i : ℂ)*(-1:ℂ)^i)*i.factorial)) using 1
  funext z
  dsimp [shiftFactor]
  ring

noncomputable def shiftedMoment (z : ℂ) (a b : ℕ) (u : ℂ) : ℂ :=
  (z+u)^a * (conj z-conj u)^b * (Real.exp (-‖u‖^2) : ℂ)

private theorem shifted_expand (z : ℂ) (a b : ℕ) (u : ℂ) :
    shiftedMoment z a b u = ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1),
      shiftFactor z a b i j * (u^i*(conj u)^j * (Real.exp (-‖u‖^2) : ℂ)) := by
  unfold shiftedMoment
  rw [add_comm z u, show conj z-conj u = (-1)*conj u+conj z by ring,add_pow,add_pow]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [shiftFactor,mul_pow]
  ring

theorem shiftedMoment_integrable (z : ℂ) (a b : ℕ) : Integrable (shiftedMoment z a b) := by
  simp_rw [show shiftedMoment z a b = _ from funext (shifted_expand z a b)]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_gaussian_monomial i j).const_mul _

theorem shiftedMoment_integral (z : ℂ) (a b : ℕ) :
    (∫ u, shiftedMoment z a b u) = (π : ℂ)*wickPolynomial z a b := by
  simp_rw [shifted_expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_gaussian_monomial i j).const_mul (shiftFactor z a b i j))]
  simp only [wickPolynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (integrable_gaussian_monomial i j).const_mul _)]
  simp_rw [integral_const_mul,gaussian_mixed_moment,mul_ite,mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hi : i ∈ Finset.range (b+1)
  · simp [hi,mul_left_comm]
  · have hb : b < i := by simpa using hi
    simp [hi,shiftFactor,Nat.choose_eq_zero_of_lt hb]

end Grothendieck
