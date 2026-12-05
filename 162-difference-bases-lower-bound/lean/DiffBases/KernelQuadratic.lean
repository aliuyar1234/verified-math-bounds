import DiffBases.KernelSpectral

open MeasureTheory Real Set

namespace DiffBases.KernelGrid

def Polynomial.linearTerm (p : Polynomial) : ℚ :=
  (p.modes.map (fun v ↦ v.frequency*(v.s:ℚ))).sum/p.normalization

theorem Polynomial.quadratic_lower (p : Polynomial) (hn : 0 < p.normalization)
    (hv : ∀ v ∈ p.modes, v.term.valid = true) (z : ℝ) :
    (p.atZero:ℝ)+(p.linearTerm:ℝ)*z-(p.curvature:ℝ)*z^2 ≤ p.value z := by
  have H (ms : List Mode) (hs : ∀ v ∈ ms, v.term.valid = true) :
      ((ms.map Mode.c).sum:ℝ) + ((ms.map (fun v ↦ v.frequency*(v.s:ℚ))).sum:ℝ)*z -
      ((ms.map (fun v ↦ v.term.curvature)).sum:ℝ)*z^2 ≤
      (ms.map (fun v ↦ v.term.value z)).sum := by
    induction ms with
    | nil => simp
    | cons v vs ih =>
      have ht := ih (fun w hw ↦ hs w (List.mem_cons_of_mem _ hw))
      have he := (abs_le.mp (v.term.tangent_error (hs _ List.mem_cons_self) 0 z)).1
      simp only [KernelTerm.value,KernelTerm.slope,Mode.term,mul_zero,cos_zero,sin_zero,mul_one,
        zero_add,add_zero,sub_zero,Rat.cast_intCast] at he
      simp only [List.map_cons,List.sum_cons,Int.cast_add,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast]
      simp only [KernelTerm.value,Mode.term,Rat.cast_intCast] at ht ⊢
      linarith
  have hh := H p.modes hv
  unfold Polynomial.value Polynomial.atZero Polynomial.curvature Polynomial.linearTerm kernelValue
  simp only [List.map_map,Function.comp_def,Rat.cast_div,Rat.cast_add,Rat.cast_intCast]
  have hp : (0:ℝ) < p.normalization := by exact_mod_cast hn
  apply (le_div_iff₀ hp).mpr
  field_simp
  simp only [Rat.cast_list_sum,List.map_map,Function.comp_def] at hh ⊢
  linarith

theorem Polynomial.integrable (p : Polynomial) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun x ↦ p.value (g x)) μ := by
  have H (ms : List Mode) : Integrable (fun x ↦ (ms.map (fun v ↦ v.term.value (g x))).sum) μ := by
    induction ms with
    | nil => simp
    | cons v vs ih => simpa only [List.map_cons,List.sum_cons,Pi.add_def] using (v.term.integrable_value μ hg).add ih
  have h := (((integrable_const (p.zero:ℝ)).add (H p.modes)).add (integrable_const (p.shift:ℝ))).div_const (p.normalization:ℝ)
  simpa only [Polynomial.value,kernelValue,List.map_map,Function.comp_def,Rat.cast_intCast,Pi.add_apply] using h

/-- Only the linear moment of the chosen part of the law has to vanish. -/
theorem Polynomial.local_quadratic (p : Polynomial) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {S : Set ℝ} {c e : ℝ} (he : e=1 ∨ e= -1) (hn : 0 < p.normalization)
    (hv : ∀ v ∈ p.modes, v.term.valid = true)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ p.value (e*(x-c)))
    (h1 : IntegrableOn (fun x : ℝ ↦ x-c) S μ)
    (h2 : IntegrableOn (fun x : ℝ ↦ (x-c)^2) S μ)
    (hmean : ∫ x in S, x-c ∂μ = 0) :
    μ.real S*(p.atZero:ℝ)-(p.curvature:ℝ)*(∫ x in S, (x-c)^2 ∂μ) ≤
      ∫ x, p.value (e*(x-c)) ∂μ := by
  have hpoly := p.integrable μ (g:=fun x : ℝ ↦ e*(x-c)) (by fun_prop)
  have he2 (x : ℝ) : (e*(x-c))^2 = (x-c)^2 := by rcases he with rfl | rfl <;> ring
  have hlin : IntegrableOn (fun x : ℝ ↦ ((p.atZero:ℝ)+(p.linearTerm:ℝ)*e*(x-c))-
      (p.curvature:ℝ)*(x-c)^2) S μ :=
    ((integrable_const _).add (h1.const_mul _)).sub (h2.const_mul _)
  have lowerBound := integral_mono hlin hpoly.integrableOn (fun x ↦ by
    simpa only [mul_assoc,he2] using p.quadratic_lower hn hv (e*(x-c)))
  rw [integral_sub (f:=fun x : ℝ ↦ (p.atZero:ℝ)+(p.linearTerm:ℝ)*e*(x-c)) (g:=fun x ↦ (p.curvature:ℝ)*(x-c)^2) ((integrable_const _).add (h1.const_mul _)) (h2.const_mul _),
    integral_add (integrable_const _) (h1.const_mul _),integral_const_mul,integral_const_mul,hmean,
    setIntegral_const,smul_eq_mul,mul_zero,add_zero] at lowerBound
  exact lowerBound.trans (setIntegral_le_integral hpoly h0)

end DiffBases.KernelGrid
