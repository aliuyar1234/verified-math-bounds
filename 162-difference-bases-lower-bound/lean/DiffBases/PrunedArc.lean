import DiffBases.CliqueKernel
import DiffBases.PrunedKernel
import DiffBases.KernelQuadratic
import DiffBases.PeakInputs

open MeasureTheory Real Set Finset

namespace DiffBases

open KernelGrid KernelGrid.Data Certificate

private theorem pruned_term_valid : ∀ v ∈ pruned.modes, v.term.valid = true := by decide +kernel

theorem pruned_quadratic (z : ℝ) : 1-(pruned.curvature:ℝ)*z^2 ≤ pruned.value z := by
  have H := pruned.quadratic_lower (by decide +kernel) pruned_term_valid z
  rw [show pruned.atZero=1 by decide +kernel, show pruned.linearTerm=0 by decide +kernel] at H
  simpa only [Rat.cast_zero,Rat.cast_one,zero_mul,add_zero] using H

/-- Two sites in the same short arc of a law of diameter d use the same
integer lift. Otherwise the two sites would be farther than d apart. -/
theorem equal_arc_lift {L c x y s d : ℝ} (hL : 0 < L) (hgap : d+2*s < L)
    (hx : |centeredCoordinate L c x| ≤ s) (hy : |centeredCoordinate L c y| ≤ s)
    (hxy : |x-y| ≤ d) :
    x-y = centeredCoordinate L c x - centeredCoordinate L c y := by
  let k := round (L⁻¹*(x-c))-round (L⁻¹*(y-c))
  have he : x-y-(centeredCoordinate L c x - centeredCoordinate L c y) = (k:ℝ)*L := by
    unfold centeredCoordinate k; push_cast; ring
  have ht := abs_sub (x-y) (centeredCoordinate L c x - centeredCoordinate L c y)
  have hc := (abs_sub (centeredCoordinate L c x) (centeredCoordinate L c y)).trans (add_le_add hx hy)
  rw [he,abs_mul,abs_of_pos hL] at ht
  have hk : k=0 := by
    by_contra hn
    have hh : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |k| by have h := abs_pos.mpr hn; omega)
    linarith [mul_le_mul_of_nonneg_right hh hL.le]
  rw [hk,Int.cast_zero,zero_mul] at he
  linarith

noncomputable def centeredArc (L c s : ℝ) := {y : ℝ | |centeredCoordinate L c y| ≤ s}

theorem centeredArc_measurable (L c s : ℝ) : MeasurableSet (centeredArc L c s) :=
  measurableSet_le (centeredCoordinate_measurable L c).norm measurable_const

theorem pruned_arc_integral {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 4000000/9737931 ≤ correlation f t)
    {c s b : ℝ} (hs : s ≤ 15/100) (hb : |b| ≤ s) :
    (∫ x in centeredArc shortPeriod c s, 1-(pruned.curvature:ℝ)*(centeredCoordinate shortPeriod c x-b)^2
      ∂densityLaw f) ≤ (pruned.upper lineU:ℝ) := by
  let L := shortPeriod
  let T := centeredCoordinate L c
  let B := centeredArc L c s
  let K := (pruned.curvature:ℝ)
  let φ := B.indicator (fun x ↦ 1-K*(T x-b)^2)
  have hL : 1398/1000 < L := by dsimp [L,shortPeriod]; linarith [trialPeriod.1]
  have hL' : 0 < L := by linarith
  have hgap : 1+2*s < L := by linarith
  have hB := centeredArc_measurable L c s
  have hT := centeredCoordinate_measurable L c
  let : IsProbabilityMeasure (densityLaw f) := density_probability hint hnn hi
  have hK : 0 ≤ K := by
    dsimp only [K]; exact_mod_cast (show 0 ≤ pruned.curvature by decide +kernel)
  have hφ : Integrable φ (densityLaw f) := by
    refine (integrable_const (1+K*(2*s)^2 : ℝ)).mono' ((measurable_const.sub (measurable_const.mul
      ((hT.sub measurable_const).pow_const 2))).indicator hB |>.aestronglyMeasurable) ?_
    filter_upwards with x
    by_cases h : x ∈ B
    · have htx : |T x| ≤ s := h
      have hh := pow_le_pow_left₀ (abs_nonneg (T x-b)) ((abs_sub _ _).trans (add_le_add htx hb)) 2
      rw [sq_abs] at hh
      simp only [φ,indicator_of_mem h,Real.norm_eq_abs]
      apply abs_le.mpr
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh hK,mul_nonneg hK (sq_nonneg (T x-b)),mul_nonneg hK (sq_nonneg (2*s))]
    · simp [φ,h,show 0 ≤ 1+K*(2*s)^2 by positivity]
  rw [← integral_indicator hB]
  apply pruned_polynomial_bound hf hint hnn hi hfloor hφ pruned (by decide +kernel) pruned_term_valid
    (List.all_eq_true.mp all_line_spectral_modes.1)
  intro n x w hc
  by_cases h : ∃ i, w i ≠ 0 ∧ x i ∈ B
  · obtain ⟨i,hiw,hiB⟩ := h
    let origin := x i - T (x i)+b
    refine ⟨origin,1,Or.inl rfl,?_⟩
    intro k hw
    rw [one_mul]
    have hdist := hc.2.2 k i hw hiw
    have hsmall : |T (x i)| ≤ s := hiB
    by_cases hk : x k ∈ B
    · have hsmall' : |T (x k)| ≤ s := hk
      have he := equal_arc_lift hL' hgap hsmall' hsmall hdist
      have he' : x k-origin = T (x k)-b := by dsimp [origin]; dsimp only [T] at *; linarith
      rw [he']
      simpa only [φ,indicator_of_mem hk] using pruned_quadratic (T (x k)-b)
    · rw [show φ (x k)=0 from indicator_of_notMem hk _]
      apply pruned_nonnegative
      have H := abs_add_le (x k-x i) (T (x i)-b)
      have hh := (abs_sub (T (x i)) b).trans (add_le_add hsmall hb)
      rw [show x k-origin = (x k-x i)+(T (x i)-b) by dsimp [origin]; ring]
      linarith
  · obtain ⟨i,hiw⟩ : ∃ i, w i ≠ 0 := by
      by_contra! hz
      have H := hc.2.1
      simp [hz] at H
    refine ⟨x i,1,Or.inl rfl,?_⟩
    intro k hw
    have hk : x k ∉ B := fun hk ↦ h ⟨k,hw,hk⟩
    rw [one_mul,show φ (x k)=0 from indicator_of_notMem hk _]
    exact pruned_nonnegative ((hc.2.2 k i hw hiw).trans (by norm_num))

end DiffBases
