import DiffBases.ReplaySoundness

open MeasureTheory Real

namespace DiffBases.Certificate

/-- Two independent centered seed samples have twice the seed second moment. -/
theorem centered_pair_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h1 : Integrable (fun y : ℝ ↦ y) μ) (h2 : Integrable (fun y : ℝ ↦ y^2) μ)
    (hmean : ∫ y, y ∂μ = 0) :
    (∫ p : ℝ×ℝ, (p.1-p.2)^2 ∂μ.prod μ) = 2*∫ y, y^2 ∂μ := by
  let c := fun _ : ℝ ↦ (1:ℝ)
  let v := fun y : ℝ ↦ y^2
  have hc : Integrable c μ := integrable_const _
  have he (p : ℝ×ℝ) : (p.1-p.2)^2 = v p.1*c p.2+c p.1*v p.2-2*(p.1*p.2) := by
    dsimp [v,c]; ring
  simp_rw [he]
  rw [integral_sub (f:=fun p : ℝ×ℝ ↦ v p.1*c p.2+c p.1*v p.2) (g:=fun p ↦ 2*(p.1*p.2)) ((h2.mul_prod hc).add (hc.mul_prod h2)) ((h1.mul_prod h1).const_mul _),
    integral_add (h2.mul_prod hc) (hc.mul_prod h2), integral_const_mul (2:ℝ),
    integral_prod_mul v c, integral_prod_mul c v,integral_prod_mul (fun y : ℝ ↦ y) (fun y : ℝ ↦ y)]
  simp [c,v,hmean,two_mul]

/-- Integrating the two pointwise clipping inequalities gives the two lower
bounds on the amount by which a unit seed window falls short of one. -/
theorem seed_pair_loss (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ y ∂μ, |y| ≤ 1) (hmean : ∫ y, y ∂μ = 0) :
    let x := ∫ y, y^2 ∂μ
    max (x/2) (2*x-4*x*sqrt x-x^2) ≤ ∫ p : ℝ×ℝ, min 1 ((p.1-p.2)^2) ∂μ.prod μ := by
  let x := ∫ y, y^2 ∂μ
  let b := ∫ y, |y| ∂μ
  have h1 : Integrable (fun y : ℝ ↦ y) μ := (integrable_const (1:ℝ)).mono' (by fun_prop) hs
  have h2 : Integrable (fun y : ℝ ↦ y^2) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hs] with y hy
    simpa [Real.norm_eq_abs,abs_pow] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hab : Integrable (fun y : ℝ ↦ |y|) μ := h1.abs
  have hx : 0 ≤ x := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hb : b ≤ sqrt x := by
    have H : 0 ≤ ∫ y, (|y|-b)^2 ∂μ := integral_nonneg (fun y ↦ sq_nonneg _)
    have he (y : ℝ) : (|y|-b)^2 = y^2-(2*b)*|y|+b^2 := by nlinarith [sq_abs y]
    simp_rw [he] at H
    rw [integral_add (f:=fun y : ℝ ↦ y^2-(2*b)*|y|) (g:=fun _ ↦ b^2) (h2.sub (hab.const_mul _)) (integrable_const _),
      integral_sub h2 (hab.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul] at H
    exact Real.le_sqrt_of_sq_le (by dsimp only [b,x] at *; linarith)
  let Q (p : ℝ×ℝ) := (p.1-p.2)^2
  let C (p : ℝ×ℝ) := 2*(p.1^2*|p.2| + |p.1| * p.2^2) + p.1^2*p.2^2
  have hpair : ∀ᵐ p ∂μ.prod μ, |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by
    exact (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs).and (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hs)
  have hQ : Integrable Q (μ.prod μ) := by
    apply (integrable_const (4:ℝ)).mono' (by dsimp [Q]; fun_prop)
    filter_upwards [hpair] with p hh
    have H := pow_le_pow_left₀ (abs_nonneg (p.1-p.2)) ((abs_sub p.1 p.2).trans (add_le_add hh.1 hh.2)) 2
    norm_num [Q,Real.norm_eq_abs,abs_pow] at H ⊢
    exact H
  have hC : Integrable C (μ.prod μ) :=
    (((h2.mul_prod hab).add (hab.mul_prod h2)).const_mul 2).add (h2.mul_prod h2)
  have hCi : (∫ p, C p ∂μ.prod μ) = 4*x*b+x^2 := by
    unfold C
    rw [integral_add (f:=fun p : ℝ×ℝ ↦ 2*(p.1^2*|p.2| + |p.1| * p.2^2)) (g:=fun p ↦ p.1^2*p.2^2) (((h2.mul_prod hab).add (hab.mul_prod h2)).const_mul 2) (h2.mul_prod h2),
      integral_const_mul,integral_add (h2.mul_prod hab) (hab.mul_prod h2),
      integral_prod_mul (fun y : ℝ ↦ y^2) abs, integral_prod_mul abs (fun y : ℝ ↦ y^2),
      integral_prod_mul (fun y : ℝ ↦ y^2) (fun y : ℝ ↦ y^2)]
    dsimp [b,x]; ring
  have hQi : (∫ p, Q p ∂μ.prod μ) = 2*x := centered_pair_moment μ h1 h2 hmean
  have hmin : Integrable (fun p ↦ min 1 (Q p)) (μ.prod μ) := (integrable_const _).inf hQ
  change max (x/2) (2*x-4*x*sqrt x-x^2) ≤ _
  apply max_le
  · have H := integral_mono_ae (hQ.div_const 4) hmin
      (hpair.mono fun _ h ↦ seed_pair_quarter h.1 h.2)
    rw [integral_div,hQi] at H
    linarith
  · have H := integral_mono_ae (hQ.sub hC) hmin (by
      filter_upwards [hpair] with p hh
      have h := seed_pair_excess hh.1 hh.2
      have he : 2*|p.1*p.2| * (|p.1|+|p.2|) + p.1^2*p.2^2 = C p := by
        unfold C; rw [abs_mul]
        nlinarith [congrArg (·*|p.2|) (sq_abs p.1),congrArg (|p.1| * ·) (sq_abs p.2)]
      rw [he] at h
      change Q p - C p ≤ min 1 (Q p)
      change max 0 (Q p-1) ≤ C p at h
      exact le_min (by linarith [le_max_right 0 (Q p-1)]) (by linarith [le_max_left 0 (Q p-1)]))
    simp only [Pi.sub_apply] at H
    rw [integral_sub hQ hC,hQi,hCi] at H
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*x by positivity)]

end DiffBases.Certificate
