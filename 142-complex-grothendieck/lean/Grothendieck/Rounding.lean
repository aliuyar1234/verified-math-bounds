import Grothendieck.Projection
import Grothendieck.Preprocess

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace Grothendieck

private noncomputable def pairProjection {d : ℕ} (u v g : Vectors d) : Vectors 2 :=
  WithLp.toLp 2 (fun i => inner ℂ g (![u,v] i))

private theorem measurable_pairProjection {d : ℕ} (u v : Vectors d) :
    Measurable (pairProjection u v) := by unfold pairProjection; fun_prop

private noncomputable def firstVector : Vectors 2 :=
  WithLp.toLp 2 ![(1 : ℂ),0]

private noncomputable def secondVector (z : ℂ) : Vectors 2 :=
  WithLp.toLp 2 ![conj z, (Real.sqrt (1-‖z‖^2) : ℂ)]

noncomputable def gaussianPairLaw (z : ℂ) : Measure (Vectors 2) :=
  (properGaussian 2).map (pairProjection firstVector (secondVector z))

theorem gaussianPairLaw_eq {d : ℕ} (u v : Vectors d) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    gaussianPairLaw (inner ℂ v u) = (properGaussian d).map (pairProjection u v) := by
  let z := inner ℂ v u
  have hz : ‖z‖ ≤ 1 := by simpa only [z,hu,hv,mul_one] using norm_inner_le_norm (𝕜 := ℂ) v u
  have hrad : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have h11 : inner ℂ firstVector firstVector = 1 := by
    change (∑ i : Fin 2, ![(1 : ℂ),0] i * conj (![(1 : ℂ),0] i)) = 1
    simp [Fin.sum_univ_two]
  have h22 : inner ℂ (secondVector z) (secondVector z) = 1 := by
    change (∑ i : Fin 2, ![conj z,(Real.sqrt (1-‖z‖^2) : ℂ)] i *
      conj (![conj z,(Real.sqrt (1-‖z‖^2) : ℂ)] i)) = 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.conj_conj, Complex.conj_ofReal]
    rw [mul_comm (conj z), Complex.mul_conj', ← sq]
    exact_mod_cast (show ‖z‖^2+Real.sqrt (1-‖z‖^2)^2=1 by rw [Real.sq_sqrt hrad]; ring)
  have h21 : inner ℂ (secondVector z) firstVector = z := by
    simp [PiLp.inner_apply, firstVector, secondVector, Fin.sum_univ_two]
  have h12 : inner ℂ firstVector (secondVector z) = inner ℂ u v := by
    exact (inner_conj_symm firstVector (secondVector z)).symm.trans
      ((congrArg (starRingEnd ℂ) h21).trans (inner_conj_symm u v))
  apply gaussianProjection_eq_of_gram (![firstVector,secondVector z]) (![u,v])
  intro i j
  fin_cases i <;> fin_cases j
  · exact h11.trans (by simp [hu])
  · exact h12
  · exact h21
  · exact h22.trans (by simp [hv])

private noncomputable def pairResponse (F : ℂ × ℂ → ℂ) (p : Vectors 2 × Vectors 2) : ℂ :=
  F (p.1 0,p.2 0) * star (F (p.1 1,p.2 1))

noncomputable def gaussianRoundingKernel (A B : ℂ → ℂ) (F : ℂ × ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ p, pairResponse F p ∂(gaussianPairLaw (A z)).prod (gaussianPairLaw (B z))

/-- The same two Gaussian draws round every row and column of a finite matrix. -/
theorem gaussianRoundingKernel_valid (A B : ℂ → ℂ) (F : ℂ × ℂ → ℂ) (hf : Measurable F)
    (h1 : ∀ x, ‖F x‖ ≤ 1)
    (hA : ∀ {m n} (X : Fin m → Fin n → ℂ), Gram X → Gram (fun i j => A (X i j)))
    (hB : ∀ {m n} (X : Fin m → Fin n → ℂ), Gram X → Gram (fun i j => B (X i j))) :
    RoundingKernel (gaussianRoundingKernel A B F) := by
  apply roundingKernel_of_joint
  intro m n X hX
  obtain ⟨d,u,v,hu,hv,hAX⟩ := hA X hX
  obtain ⟨e,s,t,hs,ht,hBX⟩ := hB X hX
  let μ := (properGaussian d).prod (properGaussian e)
  let a (p : Vectors d × Vectors e) i := F (inner ℂ p.1 (u i),inner ℂ p.2 (s i))
  let b (p : Vectors d × Vectors e) j := F (inner ℂ p.1 (v j),inner ℂ p.2 (t j))
  refine ⟨_,inferInstance,μ,inferInstance,a,b,ae_of_all _ (fun p i => h1 _),
    ae_of_all _ (fun p j => h1 _),?_⟩
  intro i j
  constructor
  · apply (integrable_const (μ := μ) (1 : ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold a b
      fun_prop
    · apply ae_of_all
      intro p
      rw [norm_mul, norm_star]
      exact (mul_le_mul (h1 _) (h1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · unfold gaussianRoundingKernel
    have h₁ : A (X i j) = inner ℂ (v j) (u i) := hAX i j
    have h₂ : B (X i j) = inner ℂ (t j) (s i) := hBX i j
    rw [h₁, h₂, gaussianPairLaw_eq _ _ (hu i) (hv j),
      gaussianPairLaw_eq _ _ (hs i) (ht j), Measure.map_prod_map _ _
      (measurable_pairProjection _ _) (measurable_pairProjection _ _), integral_map]
    · rfl
    · exact ((measurable_pairProjection _ _).prodMap (measurable_pairProjection _ _)).aemeasurable
    · apply Measurable.aestronglyMeasurable
      unfold pairResponse
      fun_prop

instance (z : ℂ) : IsProbabilityMeasure (gaussianPairLaw z) := by
  unfold gaussianPairLaw
  infer_instance

private noncomputable def rotateFirst (a : Circle) (x : Vectors 2) : Vectors 2 :=
  WithLp.toLp 2 ![(a : ℂ)*x 0,x 1]

private theorem measurable_rotateFirst (a : Circle) : Measurable (rotateFirst a) := by
  unfold rotateFirst
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- Rotating the correlation amounts to rotating just the first observation. -/
theorem gaussianPairLaw_rotateFirst (a : Circle) (z : ℂ) :
    gaussianPairLaw (a*z) = (gaussianPairLaw z).map (rotateFirst a) := by
  let u := firstVector
  let v := secondVector z
  let v' := secondVector (a*z)
  have gram : ∀ i j : Fin 2, inner ℂ (![u,v'] i) (![u,v'] j) =
      inner ℂ (![(a : ℂ) • u,v] i) (![(a : ℂ) • u,v] j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [u,v,v',firstVector,secondVector,PiLp.inner_apply,Fin.sum_univ_two,
        mul_comm, mul_assoc, norm_smul, EuclideanSpace.norm_eq]
  have h := gaussianProjection_eq_of_gram (![u,v']) (![(a : ℂ) • u,v]) gram
  rw [gaussianPairLaw, gaussianPairLaw, Measure.map_map (measurable_rotateFirst a)
    (measurable_pairProjection _ _)]
  refine h.trans ?_
  congr 1
  funext g
  ext i
  fin_cases i <;> simp [u,v,rotateFirst,pairProjection,inner_smul_right]

private theorem halfGaussian_realProjection {d : ℕ} (u : Vectors d) (hu : ‖u‖ = 1) :
    (properGaussian d).map (fun g => inner ℝ g u) = gaussianReal 0 (1/2) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal]
  have h := halfGaussian_charFun (Vectors d) (t • u)
  rw [charFun_apply, norm_smul, hu, mul_one, Real.norm_eq_abs] at h
  simp only [real_inner_smul_right, Complex.ofReal_mul] at h
  rw [← Complex.ofReal_pow, sq_abs] at h
  apply h.trans
  congr 1
  push_cast
  ring

/-- The first coordinate has a nondegenerate Gaussian real part at every correlation. -/
theorem gaussianPairLaw_first_ne_zero (z : ℂ) : ∀ᵐ p ∂gaussianPairLaw z, p 0 ≠ 0 := by
  have hn : ‖firstVector‖ = 1 := by
    simp [firstVector, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1/2) (by norm_num)
  have ht : ∀ᵐ t ∂gaussianReal 0 (1/2), t ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  rw [← halfGaussian_realProjection firstVector hn] at ht
  have hg0 := (ae_map_iff (by fun_prop) (show MeasurableSet {t : ℝ | t ≠ 0} from
    (measurableSet_singleton (0 : ℝ)).compl)).mp ht
  apply (ae_map_iff (measurable_pairProjection _ _).aemeasurable
    (show MeasurableSet {p : Vectors 2 | p 0 ≠ 0} from
      (measurableSet_singleton (0 : ℂ)).compl.preimage (by fun_prop))).mpr
  filter_upwards [hg0] with g hg
  intro h
  apply hg
  change inner ℂ g firstVector = 0 at h
  have he : inner ℝ g firstVector = (inner ℂ g firstVector).re := by
    simp only [PiLp.inner_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  rw [he,h,Complex.zero_re]

/-- Joint Gaussian rotation gives the charge of a disk-valued rule; values at null
coordinate slices do not affect the integral. -/
theorem gaussianRoundingKernel_charge {A B : ℂ → ℂ} {F : ℂ × ℂ → ℂ}
    (hF : Measurable F)
    (hc : ∀ (a : Circle) (z w : ℂ), z ≠ 0 → w ≠ 0 → F (a*z,a*w) = a*F (z,w))
    (hA : ∀ (a : Circle) z, A (a*z) = a*A z)
    (hB : ∀ (a : Circle) z, B (a*z) = a*B z)
    (a : Circle) (z : ℂ) :
    gaussianRoundingKernel A B F (a*z) = a*gaussianRoundingKernel A B F z := by
  unfold gaussianRoundingKernel
  rw [hA, hB, gaussianPairLaw_rotateFirst a (A z), gaussianPairLaw_rotateFirst a (B z),
    Measure.map_prod_map _ _ (measurable_rotateFirst a) (measurable_rotateFirst a),
    integral_map ((measurable_rotateFirst a).prodMap (measurable_rotateFirst a)).aemeasurable
      (by apply Measurable.aestronglyMeasurable; unfold pairResponse; fun_prop), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (gaussianPairLaw_first_ne_zero (A z)),
    Measure.quasiMeasurePreserving_snd.ae (gaussianPairLaw_first_ne_zero (B z))] with p hz hw
  change F (a*p.1 0,a*p.2 0) * star (F (p.1 1,p.2 1)) = _
  rw [hc a _ _ hz hw]
  exact mul_assoc _ _ _

end Grothendieck
