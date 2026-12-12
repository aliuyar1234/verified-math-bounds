module

public import Track175.Torus

@[expose] public section

/-! Fourier normalization on the actual three-dimensional torus.
The spectrum is indexed by lattice points, so repeated radii need no grouping. -/
noncomputable section
namespace Track175
open Set MeasureTheory UnitAddTorus
open scoped ENNReal ComplexConjugate

abbrev Mode := Fin 3 → ℤ

def bit (A : Set Torus) : Torus → ℂ := A.indicator 1

def density (A : Set Torus) : ℝ := (haar A).toReal

def weight (A : Set Torus) (n : Mode) : ℝ :=
  ‖mFourierCoeff (bit A) n‖ ^ 2 / density A

theorem bit_memLp {A : Set Torus} (hA : MeasurableSet A) : MemLp (bit A) 2 haar :=
  memLp_indicator_const _ hA.nullMeasurableSet (1 : ℂ) (.inr (measure_ne_top haar A))

theorem coeff_congr {f g : Torus → ℂ} (h : f =ᵐ[haar] g) (n : Mode) :
    mFourierCoeff f n = mFourierCoeff g n := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem bit_zero_coeff {A : Set Torus} (hA : MeasurableSet A) :
    mFourierCoeff (bit A) 0 = (density A : ℂ) := by
  simp only [mFourierCoeff, neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul]
  change (∫ x, A.indicator (1 : Torus → ℂ) x ∂haar) = _
  rw [integral_indicator hA, Pi.one_def, setIntegral_const]
  simp [density, measureReal_def]

theorem weight_zero {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A) :
    weight A 0 = density A := by
  rw [weight, bit_zero_coeff hA, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
    sq, mul_div_cancel_right₀ _ hd.ne']

theorem weight_nonneg (A : Set Torus) (n : Mode) : 0 ≤ weight A n :=
  div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

theorem weight_sum {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A) :
    HasSum (weight A) 1 := by
  let f := (bit_memLp hA).toLp (bit A)
  have he : f =ᵐ[haar] bit A := (bit_memLp hA).coeFn_toLp
  have ht := hasSum_sq_mFourierCoeff f
  have hnorm : (∫ x, ‖f x‖ ^ 2 ∂haar) = density A := by
    refine (integral_congr_ae ?_).trans (integral_indicator_one (μ := haar) hA)
    filter_upwards [he] with x hx
    by_cases h : x ∈ A <;> simp [hx, bit, h]
  change HasSum (fun n => ‖mFourierCoeff f n‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂haar) at ht
  rw [hnorm] at ht
  have hh := ht.div_const (density A)
  rw [div_self hd.ne'] at hh
  exact hh.congr_fun fun n => by rw [coeff_congr he]; rfl

theorem character_add (n : Mode) (x y : Torus) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem character_unit (n : Mode) (x : Torus) :
    mFourier n x * mFourier (-n) x = 1 := by
  rw [← mFourier_add, add_neg_cancel, mFourier_zero, ContinuousMap.one_apply]

theorem shift_coeff (f : Torus → ℂ) (u : Torus) (n : Mode) :
    mFourierCoeff (fun x => f (x + u)) n = mFourier n u * mFourierCoeff f n := by
  change (∫ x, mFourier (-n) x • f (x + u) ∂haar) =
    mFourier n u * ∫ x, mFourier (-n) x • f x ∂haar
  rw [← integral_add_right_eq_self (μ := haar) (fun x => mFourier (-n) x • f x) u,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [smul_eq_mul, character_add]
    calc
      _ = mFourier (-n) x * f (x + u) * 1 := (mul_one _).symm
      _ = _ := by rw [← character_unit n u]; ring

theorem parseval_pair {f g : Torus → ℂ} (hf : MemLp f 2 haar) (hg : MemLp g 2 haar) :
    HasSum (fun n => conj (mFourierCoeff f n) * mFourierCoeff g n)
      (∫ x, conj (f x) * g x ∂haar) := by
  have h := hasSum_prod_mFourierCoeff (hf.toLp f) (hg.toLp g)
  have he : (∫ x, conj (f x) * g x ∂haar) =
      ∫ x, conj (hf.toLp f x) * hg.toLp g x ∂haar := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  rw [he]
  refine h.congr_fun fun n => ?_
  exact congrArg₂ (· * ·) (congrArg (starRingEnd ℂ) (coeff_congr hf.coeFn_toLp n).symm)
    (coeff_congr hg.coeFn_toLp n).symm

/-- At every displacement the two-point correlation is the Fourier transform
of the positive normalized spectral weights. -/
theorem autocorrelation {A : Set Torus} (hA : MeasurableSet A) (u : Torus) :
    HasSum (fun n => (weight A n : ℂ) * mFourier n u)
      ((∫ x, conj (bit A x) * bit A (x + u) ∂haar) / (density A : ℂ)) := by
  have hm : MemLp (fun x => bit A (x + u)) 2 haar :=
    (bit_memLp hA).comp_measurePreserving (measurePreserving_add_right haar u)
  have hp := (parseval_pair (bit_memLp hA) hm).div_const (density A : ℂ)
  refine hp.congr_fun ?_
  intro n
  simp only [shift_coeff, weight, Complex.ofReal_div, Complex.ofReal_pow]
  rw [← Complex.mul_conj']
  ring

theorem gap_spectral_zero {p : ℝ} {A : Set Torus} (hA : MeasurableSet A)
    (hg : HasGap p A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : Space, |‖v‖ - 1| < ε →
      HasSum (fun n => (weight A n : ℂ) * mFourier n (wrap p v)) 0 := by
  obtain ⟨ε, hε, h⟩ := hg
  refine ⟨ε, hε, fun v hv => ?_⟩
  have hz : (fun x => conj (bit A x) * bit A (x + wrap p v)) = 0 := by
    funext x
    by_cases hx : x ∈ A
    · simp [bit, h x hx v hv]
    · simp [bit, hx]
  have hs := autocorrelation hA (wrap p v)
  simp only [hz, Pi.zero_def, integral_zero, zero_div] at hs
  exact hs

end Track175
