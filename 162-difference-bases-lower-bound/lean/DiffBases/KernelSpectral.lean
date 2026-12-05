import DiffBases.GridParameters
import DiffBases.Branches
import DiffBases.DensityMeasure

open Real MeasureTheory

namespace DiffBases

noncomputable def spectralModulus (μ : Measure ℝ) (w : ℝ) : ℝ :=
  sqrt ((∫ x, cos (w*x) ∂μ)^2+(∫ x, sin (w*x) ∂μ)^2)

theorem density_spectralModulus {f : ℝ → ℝ} (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x) (w : ℝ) :
    spectralModulus (densityLaw f) w = amplitude f w := by
  have H (g : ℝ → ℝ) : (∫ x, g x ∂densityLaw f) = ∫ x, f x*g x := by
    rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (by filter_upwards with x; finiteness)]
    simp [ENNReal.toReal_ofReal (hnn _),smul_eq_mul]
  simp only [spectralModulus,amplitude,H]

namespace KernelTerm

private theorem cosint (μ : Measure ℝ) [IsFiniteMeasure μ] {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ cos (g x)) μ := (integrable_const (1:ℝ)).mono'
      ((continuous_cos.comp hg).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ abs_cos_le_one (g x))

private theorem sinint (μ : Measure ℝ) [IsFiniteMeasure μ] {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ sin (g x)) μ := (integrable_const (1:ℝ)).mono'
      ((continuous_sin.comp hg).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ abs_sin_le_one (g x))

theorem integrable_value (v : KernelTerm) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun x ↦ v.value (g x)) μ := by
  unfold value
  exact ((cosint μ (continuous_const.mul hg)).const_mul _).add ((sinint μ (continuous_const.mul hg)).const_mul _)

/-- Translation and reflection act by orthogonal transformations on a pair of
sine and cosine coefficients. This pays their joint amplitude once. -/
theorem translated_bound (v : KernelTerm) (hv : v.valid = true) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (c : ℝ) (e : ℝ) (he : e = 1 ∨ e = -1) :
    (∫ x, v.value (e*(x-c)) ∂μ) ≤ v.amplitudeBound*spectralModulus μ v.frequency := by
  let w : ℝ := v.frequency
  let a := (v.cosine:ℝ)*cos (w*c) - e*v.sine*sin (w*c)
  let b := (v.cosine:ℝ)*sin (w*c) + e*v.sine*cos (w*c)
  let X := ∫ x, cos (w*x) ∂μ
  let Y := ∫ x, sin (w*x) ∂μ
  have hs : a^2+b^2=(v.cosine:ℝ)^2+(v.sine:ℝ)^2 := by
    dsimp [a,b]
    rcases he with rfl | rfl <;> nlinarith only [congrArg (((v.cosine:ℝ)^2+(v.sine:ℝ)^2)*·) (sin_sq_add_cos_sq (w*c))]
  have hf (x : ℝ) : v.value (e*(x-c)) = a*cos (w*x)+b*sin (w*x) := by
    unfold value
    dsimp [a,b,w]
    rcases he with rfl | rfl
    · simp [mul_sub,sin_sub,cos_sub]; ring
    · rw [show (v.frequency:ℝ)*(-1*(x-c)) = -((v.frequency:ℝ)*(x-c)) by ring,cos_neg,sin_neg]
      simp [mul_sub,sin_sub,cos_sub]; ring
  simp_rw [hf]
  rw [integral_add ((cosint μ (by fun_prop)).const_mul _) ((sinint μ (by fun_prop)).const_mul _),
    integral_const_mul,integral_const_mul]
  change a*X+b*Y ≤ (v.amplitudeBound:ℝ)*sqrt (X^2+Y^2)
  simp only [valid,decide_eq_true_eq] at hv
  have hn : (0:ℝ) ≤ v.amplitudeBound := by exact_mod_cast hv.1
  have hsq : a^2+b^2 ≤ (v.amplitudeBound:ℝ)^2 := hs.trans_le (by exact_mod_cast hv.2)
  have hc : (a*X+b*Y)^2 ≤ ((v.amplitudeBound:ℝ)*sqrt (X^2+Y^2))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a*Y-b*X),mul_le_mul_of_nonneg_right hsq (show 0 ≤ X^2+Y^2 by positivity)]
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa only [sq_abs] using hc))

end KernelTerm

namespace KernelGrid

def Polynomial.upper (p : Polynomial) (u : ℚ → ℚ) : ℚ :=
  (p.zero+p.shift+(p.modes.map (fun v ↦ v.amplitudeBound*u v.frequency)).sum)/p.normalization

theorem Polynomial.spectral_bound_real (p : Polynomial) (hpos : 0 < p.normalization)
    (hv : ∀ v ∈ p.modes, v.term.valid = true) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (u : ℚ → ℝ) (hu : ∀ v ∈ p.modes, spectralModulus μ v.frequency ≤ u v.frequency)
    (c e : ℝ) (he : e=1 ∨ e= -1) :
    (∫ x, p.value (e*(x-c)) ∂μ) ≤ ((p.zero:ℝ)+(p.shift:ℝ)+(p.modes.map (fun v ↦ (v.amplitudeBound:ℝ)*u v.frequency)).sum)/(p.normalization:ℝ) := by
  let g (x : ℝ) := e*(x-c)
  have hg : Continuous g := by unfold g; fun_prop
  have sums (s : List Mode) (hs : ∀ v ∈ s, v ∈ p.modes) :
      Integrable (fun x ↦ (s.map (fun v ↦ v.term.value (g x))).sum) μ ∧
      (∫ x, (s.map (fun v ↦ v.term.value (g x))).sum ∂μ) ≤
        (s.map (fun v ↦ (v.amplitudeBound:ℝ)*u v.frequency)).sum := by
    induction s with
    | nil => simp
    | cons v vs ih =>
      have hin := hs _ List.mem_cons_self
      have h := hv _ hin
      have h0 := h
      simp only [KernelTerm.valid,decide_eq_true_eq] at h0
      have hn : 0 ≤ (v.amplitudeBound:ℝ) := by exact_mod_cast h0.1
      obtain ⟨hit,H⟩ := ih (fun z hz ↦ hs z (List.mem_cons_of_mem _ hz))
      have hi := v.term.integrable_value μ hg
      simp only [List.map_cons,List.sum_cons]
      refine ⟨hi.add hit,?_⟩
      rw [integral_add hi hit]
      exact add_le_add ((v.term.translated_bound h μ c e he).trans (mul_le_mul_of_nonneg_left (hu v hin) hn)) H
  obtain ⟨hi,H⟩ := sums p.modes (fun _ hx ↦ hx)
  have intEq (x : ℝ) : kernelValue (p.zero:ℚ) (List.map Mode.term p.modes) (e*(x-c)) =
      (p.zero:ℝ)+(p.modes.map (fun v ↦ v.term.value (g x))).sum := by simp [kernelValue,List.map_map,g,Function.comp_def]
  simp only [Polynomial.value,intEq,integral_div]
  rw [integral_add (f:=fun x : ℝ ↦ (p.zero:ℝ)+(p.modes.map (fun v ↦ v.term.value (g x))).sum)
    (g:=fun _ ↦ (p.shift:ℝ)) ((integrable_const _).add hi) (integrable_const _),
    integral_add (integrable_const _) hi]
  simp only [integral_const,probReal_univ,one_smul]
  exact div_le_div_of_nonneg_right (by linarith) (by exact_mod_cast hpos.le)

theorem Polynomial.spectral_bound (p : Polynomial) (hpos : 0 < p.normalization)
    (hv : ∀ v ∈ p.modes, v.term.valid = true) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (u : ℚ → ℚ) (hu : ∀ v ∈ p.modes, spectralModulus μ v.frequency ≤ u v.frequency)
    (c e : ℝ) (he : e=1 ∨ e= -1) :
    (∫ x, p.value (e*(x-c)) ∂μ) ≤ (p.upper u:ℝ) := by
  have H := p.spectral_bound_real hpos hv μ (fun w ↦ (u w:ℝ)) hu c e he
  simpa [Polynomial.upper,List.map_map,Function.comp_def] using H

end KernelGrid
end DiffBases
