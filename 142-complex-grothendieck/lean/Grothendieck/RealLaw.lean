import Grothendieck.Rounding
import Grothendieck.Density

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace Grothendieck

/-- In complex coordinates the canonical Gaussian has independent one-plane marginals. -/
theorem properGaussian_from_independent (d : ℕ) :
    (Measure.pi (fun _ : Fin d => halfGaussian ℂ)).map (WithLp.toLp 2) = properGaussian d := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_pi, properGaussian, halfGaussian_charFun, ← Complex.ofReal_pow,
    EuclideanSpace.norm_sq_eq]
  simp_rw [halfGaussian_charFun, ← Complex.exp_sum]
  congr 1
  simp only [← Complex.ofReal_pow, Complex.ofReal_sum]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- The two physical observations at covariance zero are independent. -/
noncomputable def packPair (p : ℂ × ℂ) : Vectors 2 := WithLp.toLp 2 ![p.1,p.2]

@[fun_prop] theorem packPair_measurable : Measurable packPair := by
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem gaussianPairLaw_zero :
    gaussianPairLaw 0 = ((halfGaussian ℂ).prod (halfGaussian ℂ)).map packPair := by
  let e := MeasurableEquiv.finTwoArrow (α := ℂ)
  have he : (Measure.pi (fun _ : Fin 2 => halfGaussian ℂ)) =
      ((halfGaussian ℂ).prod (halfGaussian ℂ)).map e.symm :=
    (measurePreserving_finTwoArrow (halfGaussian ℂ)).symm.map_eq.symm
  let u : Vectors 2 := WithLp.toLp 2 ![(1:ℂ),0]
  let v : Vectors 2 := WithLp.toLp 2 ![(0:ℂ),1]
  have hu : ‖u‖=1 := by simp [u,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  have hv : ‖v‖=1 := by simp [v,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  have hvu : inner ℂ v u=0 := by simp [u,v,PiLp.inner_apply,Fin.sum_univ_two]
  rw [← hvu,gaussianPairLaw_eq u v hu hv,← properGaussian_from_independent,he]
  have hm : Measurable (fun g : Vectors 2 => WithLp.toLp 2 (fun i => inner ℂ g (![u,v] i))) := by
    fun_prop
  rw [Measure.map_map (WithLp.measurable_toLp 2 _) e.symm.measurable]
  change Measure.map (fun g : Vectors 2 => WithLp.toLp 2 (fun i => inner ℂ g (![u,v] i)))
    (Measure.map (WithLp.toLp 2 ∘ e.symm) _) = _
  rw [Measure.map_map hm ((WithLp.measurable_toLp 2 _).comp e.symm.measurable)]
  have heq : (fun g : Vectors 2 => WithLp.toLp 2 (fun i => inner ℂ g (![u,v] i))) ∘
      (WithLp.toLp 2 ∘ e.symm) = packPair ∘ Prod.map (conj : ℂ → ℂ) conj := by
    funext g
    ext i
    fin_cases i <;> simp [e,packPair,Function.comp_def,MeasurableEquiv.finTwoArrow,u,v,
      PiLp.inner_apply,Fin.sum_univ_two]
  rw [heq, ← Measure.map_map packPair_measurable (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have hc : (halfGaussian ℂ).map (conj : ℂ → ℂ) = halfGaussian ℂ := halfGaussian_map_isometry Complex.conjLIE
  rw [hc]

/-- Independent symmetric and antisymmetric observations with real correlation `r`. -/
noncomputable def diagonalObservation (r : ℝ) (g : Fin 2 → ℂ) : Vectors 2 :=
  let x := (Real.sqrt ((1+r)/2) : ℂ) * conj (g 0)
  let y := (Real.sqrt ((1-r)/2) : ℂ) * conj (g 1)
  WithLp.toLp 2 ![x+y,x-y]

/-- This change of coordinates holds as an identity of probability measures and includes
the two endpoints, where one of the noises vanishes. -/
theorem gaussianPairLaw_real (r : ℝ) (hr : |r| ≤ 1) :
    gaussianPairLaw (r : ℂ) =
      (Measure.pi (fun _ : Fin 2 => halfGaussian ℂ)).map (diagonalObservation r) := by
  let a := Real.sqrt ((1+r)/2)
  let b := Real.sqrt ((1-r)/2)
  let u : Vectors 2 := WithLp.toLp 2 ![(a : ℂ), (b : ℂ)]
  let v : Vectors 2 := WithLp.toLp 2 ![(a : ℂ), -(b : ℂ)]
  have ha : a^2 = (1+r)/2 := Real.sq_sqrt (by linarith [(abs_le.mp hr).1])
  have hb : b^2 = (1-r)/2 := Real.sq_sqrt (by linarith [(abs_le.mp hr).2])
  have hs : a^2+b^2=1 := by rw [ha,hb]; ring
  have hd : a^2-b^2=r := by rw [ha,hb]; ring
  have hu : ‖u‖=1 := by
    simp [u, EuclideanSpace.norm_eq, Fin.sum_univ_two, hs]
  have hv : ‖v‖=1 := by
    simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_two, hs]
  have hcov : inner ℂ v u = (r : ℂ) := by
    simp only [v,u,PiLp.inner_apply,Fin.sum_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,RCLike.inner_apply',map_neg,Complex.conj_ofReal]
    exact_mod_cast (show a*a+(-b)*b=r by nlinarith only [hd])
  calc
    gaussianPairLaw (r : ℂ) = _ := hcov ▸ gaussianPairLaw_eq u v hu hv
    _ = _ := by
      rw [← properGaussian_from_independent, Measure.map_map]
      · congr 1
        funext g
        ext i
        fin_cases i
        · change inner ℂ (WithLp.toLp 2 g : Vectors 2) u = _
          simp [u, diagonalObservation, a, b, PiLp.inner_apply, Fin.sum_univ_two]
        · change inner ℂ (WithLp.toLp 2 g : Vectors 2) v = _
          simp [v, diagonalObservation, a, b, PiLp.inner_apply, Fin.sum_univ_two, sub_eq_add_neg]
      · change Measurable (fun g : Vectors 2 => WithLp.toLp 2 (fun i => inner ℂ g (![u,v] i)))
        fun_prop
      · fun_prop

private noncomputable def axisLaw (s : ℝ) : Measure ℝ :=
  gaussianReal 0 (s/2).toNNReal

private noncomputable def planeLaw (s : ℝ) : Measure (ℝ × ℝ) :=
  (axisLaw s).prod (axisLaw s)

private instance (s : ℝ) : IsProbabilityMeasure (axisLaw s) := by
  unfold axisLaw
  infer_instance

private instance (s : ℝ) : IsProbabilityMeasure (planeLaw s) := by
  unfold planeLaw
  infer_instance

private def planeValue (p : ℝ × ℝ) : ℂ := ⟨p.1,p.2⟩

@[fun_prop] private theorem measurable_planeValue : Measurable planeValue :=
  Complex.measurableEquivRealProd.symm.measurable

private theorem plane_standard : (planeLaw 1).map planeValue = halfGaussian ℂ := by
  have he : axisLaw 1 = gaussianReal 0 (1/2) := by
    unfold axisLaw
    congr 1
    apply NNReal.eq
    norm_num
  rw [← complexGaussian_from_independent, Measure.map_map (by fun_prop) (by fun_prop),
    planeLaw, he, ← (measurePreserving_finTwoArrow (gaussianReal 0 (1/2))).map_eq,
    Measure.map_map measurable_planeValue MeasurableEquiv.finTwoArrow.measurable]
  congr 1
  funext g
  apply Complex.ext <;> simp [planeValue, MeasurableEquiv.finTwoArrow]

private noncomputable def scalePlane (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt s * p.1, Real.sqrt s * p.2)

private theorem plane_scale {s : ℝ} (hs : 0 ≤ s) :
    (planeLaw 1).map (scalePlane s) = planeLaw s := by
  have he : (axisLaw 1).map (fun x => Real.sqrt s*x) = axisLaw s := by
    unfold axisLaw
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    simp [Real.sq_sqrt hs, Real.toNNReal_of_nonneg (by positivity : 0 ≤ s/2)]
    ring
  change Measure.map (Prod.map (fun x => Real.sqrt s*x) (fun x => Real.sqrt s*x))
    ((axisLaw 1).prod (axisLaw 1)) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), he]
  rfl

/-- Convert the independent diagonal coordinates back to the ordered pair of observations. -/
noncomputable def combineDiagonal (p : (ℝ × ℝ) × (ℝ × ℝ)) : Vectors 2 :=
  let x := conj (planeValue p.1) / (Real.sqrt 2 : ℂ)
  let y := conj (planeValue p.2) / (Real.sqrt 2 : ℂ)
  WithLp.toLp 2 ![x+y,x-y]

@[fun_prop] theorem measurable_combineDiagonal : Measurable combineDiagonal := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold combineDiagonal
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- The diagonal change of coordinates preserves the squared radii and turns
their difference into the two cross terms of the physical covariance. -/
theorem combineDiagonal_quadratics (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    let z := combineDiagonal p 0
    let w := combineDiagonal p 1
    z*conj z+w*conj w = (planarSq p.1 : ℂ)+(planarSq p.2 : ℂ) ∧
      z*conj w+conj z*w = (planarSq p.1 : ℂ)-(planarSq p.2 : ℂ) := by
  let L := conj (planeValue p.1)
  let R := conj (planeValue p.2)
  let d : ℂ := Real.sqrt 2
  have hd : d^2=2 := by dsimp [d]; norm_cast; exact Real.sq_sqrt (by norm_num)
  have hn : d ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
  have hs (q : ℝ × ℝ) : conj (planeValue q) * planeValue q = (planarSq q : ℂ) := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq]
    congr 1
    simp [planeValue,planarSq,pow_two,Complex.normSq_apply]
  have hL : L*conj L=(planarSq p.1 : ℂ) := by simpa [L] using hs p.1
  have hR : R*conj R=(planarSq p.2 : ℂ) := by simpa [R] using hs p.2
  change (L/d+R/d)*conj (L/d+R/d)+(L/d-R/d)*conj (L/d-R/d)=_ ∧
    (L/d+R/d)*conj (L/d-R/d)+conj (L/d+R/d)*(L/d-R/d)=_
  have hdc : conj d=d := Complex.conj_ofReal _
  simp only [map_add,map_sub,map_div₀,hdc]
  rw [← hL,← hR]
  constructor <;> field_simp [hn]
  · linear_combination -(L*conj L+R*conj R)*hd
  · linear_combination -(L*conj L-R*conj R)*hd

private theorem pair_diagonal {r : ℝ} (hr : |r| ≤ 1) :
    gaussianPairLaw (r : ℂ) = ((planeLaw (1+r)).prod (planeLaw (1-r))).map combineDiagonal := by
  let e := (MeasurableEquiv.finTwoArrow (α := ℂ))
  have hs : (Measure.pi (fun _ : Fin 2 => halfGaussian ℂ)) =
      ((halfGaussian ℂ).prod (halfGaussian ℂ)).map e.symm :=
    (measurePreserving_finTwoArrow (halfGaussian ℂ)).symm.map_eq.symm
  have h₁ : 0 ≤ 1+r := by linarith [(abs_le.mp hr).1]
  have h₂ : 0 ≤ 1-r := by linarith [(abs_le.mp hr).2]
  rw [gaussianPairLaw_real r hr, hs, ← plane_standard,
    Measure.map_prod_map _ _ measurable_planeValue measurable_planeValue,
    ← plane_scale h₁, ← plane_scale h₂,
    Measure.map_prod_map _ _ (show Measurable (scalePlane (1+r)) by unfold scalePlane; fun_prop)
      (show Measurable (scalePlane (1-r)) by unfold scalePlane; fun_prop)]
  have hm : Measurable (diagonalObservation r) := by
    unfold diagonalObservation
    apply (WithLp.measurable_toLp 2 _).comp
    apply Measurable.of_eval
    intro i
    fin_cases i <;> simp <;> fun_prop
  rw [Measure.map_map hm e.symm.measurable,
    Measure.map_map (hm.comp e.symm.measurable) (measurable_planeValue.prodMap measurable_planeValue),
    Measure.map_map measurable_combineDiagonal (by unfold scalePlane; fun_prop)]
  congr 1
  funext p
  have val (s : ℝ) (w : ℝ × ℝ) : planeValue (scalePlane s w) = (Real.sqrt s : ℂ)*planeValue w := by
    apply Complex.ext <;> simp [planeValue,scalePlane]
  ext i
  fin_cases i <;>
    simp [Function.comp_def, e, diagonalObservation, combineDiagonal, val,
      Real.sqrt_div h₁, Real.sqrt_div h₂, div_mul_eq_mul_div]

private noncomputable def planeWeight (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.pi*s)⁻¹ * Real.exp (-(planarSq p)/s)

private theorem planeWeight_nonneg {s : ℝ} (hs : 0 < s) (p : ℝ × ℝ) :
    0 ≤ planeWeight s p := by unfold planeWeight; positivity

private theorem plane_density {s : ℝ} (hs : 0 < s) :
    planeLaw s = volume.withDensity (fun p => ENNReal.ofReal (planeWeight s p)) := by
  have hh : 0 < s/2 := by positivity
  have hv : (s/2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hh).ne'
  rw [planeLaw,axisLaw,gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    Measure.volume_eq_prod]
  congr 1
  funext p
  rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, Real.coe_toNNReal _ hh.le, planeWeight, planarSq]
  rw [show 2*Real.pi*(s/2)=Real.pi*s by ring, show 2*(s/2)=s by ring, mul_mul_mul_comm,
    ← mul_inv, ← sq, Real.sq_sqrt (by positivity), ← Real.exp_add]
  congr 2
  ring

/-- The density of one standard complex Gaussian relative to planar volume. -/
theorem halfGaussian_integral (g : ℂ → ℂ) (hg : Measurable g) :
    (∫ z, g z ∂halfGaussian ℂ) =
      ∫ z : ℂ, ((Real.pi : ℂ)⁻¹*(Real.exp (-‖z‖^2) : ℂ))*g z := by
  rw [← plane_standard, integral_map measurable_planeValue.aemeasurable hg.aestronglyMeasurable,
    plane_density zero_lt_one, integral_withDensity_eq_integral_toReal_smul
      (by unfold planeWeight planarSq; fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp'
    (fun z : ℂ => ((Real.pi : ℂ)⁻¹*(Real.exp (-‖z‖^2) : ℂ))*g z)]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  have he : planarSq p = ‖planeValue p‖^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [planarSq,planeValue,Complex.normSq_apply,pow_two]
  change (ENNReal.ofReal (planeWeight 1 p)).toReal • g (planeValue p) = _
  rw [ENNReal.toReal_ofReal (planeWeight_nonneg zero_lt_one _),Complex.real_smul]
  simp [planeWeight,he,planeValue]

private theorem diagonalDensity_real {r : ℝ} (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    diagonalDensity (r : ℂ) p = ((planeWeight (1+r) p.1 * planeWeight (1-r) p.2 : ℝ) : ℂ) := by
  rw [diagonalDensity_exp]
  simp only [planeWeight, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_neg]
  rw [mul_mul_mul_comm _ (Complex.exp _) _ (Complex.exp _), ← Complex.exp_add, ← mul_inv]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

/-- The diagonal density used for complex continuation integrates the physical Gaussian
pair observable at every real correlation strictly between the endpoints. -/
theorem gaussianPairLaw_integral_density {r : ℝ} (hr : |r| < 1)
    (f : Vectors 2 → ℂ) (hf : Measurable f) :
    (∫ x, f x ∂gaussianPairLaw (r : ℂ)) =
      ∫ p, f (combineDiagonal p) * diagonalDensity (r : ℂ) p := by
  have h₁ : 0 < 1+r := by linarith [(abs_lt.mp hr).1]
  have h₂ : 0 < 1-r := by linarith [(abs_lt.mp hr).2]
  rw [pair_diagonal hr.le, integral_map measurable_combineDiagonal.aemeasurable hf.aestronglyMeasurable,
    plane_density h₁, plane_density h₂, prod_withDensity (by unfold planeWeight planarSq; fun_prop)
      (by unfold planeWeight planarSq; fun_prop), ← Measure.volume_eq_prod,
    integral_withDensity_eq_integral_toReal_smul (by unfold planeWeight planarSq; fun_prop)
      (ae_of_all _ (fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (planeWeight_nonneg h₁ _),
    ENNReal.toReal_ofReal (planeWeight_nonneg h₂ _), Complex.real_smul, diagonalDensity_real, mul_comm]

private noncomputable def diagonalWeight (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  planeWeight (1+r) p.1 * planeWeight (1-r) p.2

private theorem diagonalWeight_nonneg {r : ℝ} (hr : |r| < 1) (p) :
    0 ≤ diagonalWeight r p := mul_nonneg
      (planeWeight_nonneg (by linarith [(abs_lt.mp hr).1]) _)
      (planeWeight_nonneg (by linarith [(abs_lt.mp hr).2]) _)

private theorem pair_density_measure {r : ℝ} (hr : |r| < 1) :
    gaussianPairLaw (r : ℂ) =
      (volume.withDensity (fun p => ENNReal.ofReal (diagonalWeight r p))).map combineDiagonal := by
  have ha : 0 < 1+r := by linarith [(abs_lt.mp hr).1]
  have hb : 0 < 1-r := by linarith [(abs_lt.mp hr).2]
  rw [pair_diagonal hr.le, plane_density ha, plane_density hb,
    prod_withDensity (by unfold planeWeight planarSq; fun_prop) (by unfold planeWeight planarSq; fun_prop),
    ← Measure.volume_eq_prod]
  simp only [diagonalWeight, ENNReal.ofReal_mul (planeWeight_nonneg ha _)]

abbrev GaussianDiagonal := (ℝ × ℝ) × (ℝ × ℝ)

noncomputable def diagonalResponse (F : ℂ × ℂ → ℂ) (p : GaussianDiagonal × GaussianDiagonal) : ℂ :=
  let u := combineDiagonal p.1
  let v := combineDiagonal p.2
  F (u 0,v 0) * star (F (u 1,v 1))

noncomputable def densityKernel (F : ℂ × ℂ → ℂ) (x y : ℂ) : ℂ :=
  ∫ p, diagonalResponse F p * (diagonalDensity x p.1 * diagonalDensity y p.2)

/-- Integrating an arbitrary measurable observable against two independent Gaussian
pairs in their diagonal coordinates. -/
theorem gaussianPairs_integral_density {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1)
    (G : Vectors 2 × Vectors 2 → ℂ) (hm : Measurable G) :
    (∫ p, G p ∂(gaussianPairLaw x).prod (gaussianPairLaw y)) =
      ∫ p : GaussianDiagonal × GaussianDiagonal, G (combineDiagonal p.1,combineDiagonal p.2) *
        (diagonalDensity x p.1 * diagonalDensity y p.2) := by
  rw [pair_density_measure hx, pair_density_measure hy,
    Measure.map_prod_map _ _ measurable_combineDiagonal measurable_combineDiagonal,
    integral_map (measurable_combineDiagonal.prodMap measurable_combineDiagonal).aemeasurable hm.aestronglyMeasurable,
    prod_withDensity (by unfold diagonalWeight planeWeight planarSq; fun_prop)
      (by unfold diagonalWeight planeWeight planarSq; fun_prop), ← Measure.volume_eq_prod,
    integral_withDensity_eq_integral_toReal_smul (by unfold diagonalWeight planeWeight planarSq; fun_prop)
      (ae_of_all _ (fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  change (ENNReal.ofReal (diagonalWeight x p.1)*ENNReal.ofReal (diagonalWeight y p.2)).toReal •
    G (combineDiagonal p.1,combineDiagonal p.2) = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (diagonalWeight_nonneg hx _),
    ENNReal.toReal_ofReal (diagonalWeight_nonneg hy _)]
  simp only [Complex.real_smul, diagonalDensity_real, diagonalWeight, Complex.ofReal_mul]
  ring

/-- The product density computes the physical two-input rounding kernel for real
interior correlations. The two diagonal observations still use the same response rule. -/
theorem gaussianRoundingKernel_eq_density {A B : ℂ → ℂ} {F : ℂ × ℂ → ℂ} (hf : Measurable F)
    {z : ℂ} {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1)
    (hA : A z = (x : ℂ)) (hB : B z = (y : ℂ)) :
    gaussianRoundingKernel A B F z = densityKernel F x y := by
  unfold gaussianRoundingKernel densityKernel
  rw [hA,hB]
  apply gaussianPairs_integral_density hx hy
    (fun p : Vectors 2 × Vectors 2 => F (p.1 0,p.2 0) * star (F (p.1 1,p.2 1)))
  fun_prop

/-- On the product of the two strips the density integral obeys the product of the
one-pair masses, independently of the shape or number of radial cells. -/
theorem densityKernel_norm_le {F : ℂ × ℂ → ℂ} (hF : ∀ p, ‖F p‖ ≤ 1) {x y : ℂ}
    (hx : |x.re| < 1) (hy : |y.re| < 1) :
    ‖densityKernel F x y‖ ≤ (‖1-x^2‖/(1-x.re^2))*(‖1-y^2‖/(1-y.re^2)) := by
  have hi {z : ℂ} (hz : |z.re| < 1) : Integrable (fun p => ‖diagonalDensity z p‖) := by
    by_contra hn
    have hu := integral_undef hn
    rw [diagonalDensity_mass z hz] at hu
    have hden : 0 < 1-z.re^2 := by
      nlinarith [mul_pos (sub_pos.mpr (abs_lt.mp hz).2) (show 0 < 1+z.re by linarith [(abs_lt.mp hz).1])]
    have hz0 : 1-z^2 ≠ 0 := by
      rw [show 1-z^2 = (1-z)*(1+z) by ring]
      apply mul_ne_zero <;> intro he <;> have h := congrArg Complex.re he <;> simp at h <;>
        linarith [(abs_lt.mp hz).1,(abs_lt.mp hz).2]
    exact (div_pos (norm_pos_iff.mpr hz0) hden).ne' hu
  have hnorm (p) : ‖diagonalResponse F p‖ ≤ 1 := by
    unfold diagonalResponse
    rw [norm_mul, norm_star]
    exact (mul_le_mul (hF _) (hF _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  unfold densityKernel
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ p : GaussianDiagonal × GaussianDiagonal, ‖diagonalDensity x p.1‖ * ‖diagonalDensity y p.2‖ := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
      · rw [Measure.volume_eq_prod]
        exact (hi hx).mul_prod (hi hy)
      · apply ae_of_all
        intro p
        simp only [norm_mul]
        exact mul_le_of_le_one_left (by positivity) (hnorm p)
    _ = _ := by rw [Measure.volume_eq_prod, integral_prod_mul (fun p => ‖diagonalDensity x p‖)
      (fun p => ‖diagonalDensity y p‖), diagonalDensity_mass x hx, diagonalDensity_mass y hy]

end Grothendieck
