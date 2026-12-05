import MinimumOverlap.Step
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

/-- The second colour equals one minus the first colour on the board. -/
def otherColor (f : ℝ → ℝ) : ℝ → ℝ :=
  (Icc (0 : ℝ) 2).indicator (fun y => 1-f y)

def correlation (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, f x * otherColor f (x+t)

private def diffProb (a b : ℝ) : ℝ := a*(1-b) + b*(1-a)

private theorem diff_triangle {a b c : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) : diffProb a c ≤ diffProb a b + diffProb b c := by
  unfold diffProb
  nlinarith [mul_nonneg (mul_nonneg ha.1 hc.1) (sub_nonneg.mpr hb.2),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hc.2)) hb.1]

private def pairMass (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f x * otherColor f y + f y * otherColor f x

private theorem pair_nonneg {f : ℝ → ℝ} (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x y : ℝ) :
    0 ≤ pairMass f x y := by
  have hn (a : ℝ) : 0 ≤ otherColor f a :=
    indicator_nonneg (fun z _ => sub_nonneg.mpr (hb z).2) _
  exact add_nonneg (mul_nonneg (hb x).1 (hn y)) (mul_nonneg (hb y).1 (hn x))

private theorem pair_zero {f : ℝ → ℝ} (hs : Function.support f ⊆ Icc 0 2)
    {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 2) (y : ℝ) : pairMass f x y = 0 := by
  have hz : f x = 0 := by by_contra he; exact hx (hs he)
  simp [pairMass, otherColor, hx, hz]

private theorem pair_inside {f : ℝ → ℝ} {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 2)
    (hy : y ∈ Icc (0 : ℝ) 2) : pairMass f x y = diffProb (f x) (f y) := by
  simp [pairMass, otherColor, hx, hy, diffProb]

private theorem pair_triangle {f : ℝ → ℝ} (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    pairMass f x z ≤ pairMass f x y + pairMass f y z := by
  by_cases hx : x ∈ Icc (0 : ℝ) 2
  · by_cases hz : z ∈ Icc (0 : ℝ) 2
    · have hy : y ∈ Icc (0 : ℝ) 2 := ⟨le_trans hx.1 hxy, le_trans hyz hz.2⟩
      rw [pair_inside hx hz, pair_inside hx hy, pair_inside hy hz]
      exact diff_triangle (hb x) (hb y) (hb z)
    · rw [show pairMass f x z = pairMass f z x by unfold pairMass; ac_rfl, pair_zero hs hz]
      exact add_nonneg (pair_nonneg hb _ _) (pair_nonneg hb _ _)
  · rw [pair_zero hs hx]
    exact add_nonneg (pair_nonneg hb _ _) (pair_nonneg hb _ _)

private theorem color_integrable {f : ℝ → ℝ} (hm : Measurable f)
    (hs : Function.support f ⊆ Icc 0 2) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f := by
  have hi : Integrable ((Icc (0 : ℝ) 2).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  apply hi.mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
  by_cases hx : x ∈ Icc (0 : ℝ) 2
  · simpa only [indicator_of_mem hx, Pi.one_apply] using (hb x).2
  · have hf : f x = 0 := by by_contra h; exact hx (hs h)
    simp [hf,hx]

private theorem product_integrable {f : ℝ → ℝ} (hm : Measurable f)
    (hs : Function.support f ⊆ Icc 0 2) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (t : ℝ) :
    Integrable (fun x => f x * otherColor f (x+t)) := by
  have hother : Measurable (otherColor f) :=
    (measurable_const.sub hm).indicator measurableSet_Icc
  apply (color_integrable hm hs hb).mono'
    (hm.mul (hother.comp (measurable_id.add_const t))).aestronglyMeasurable
  filter_upwards with x
  have h := hb x
  change ‖f x * otherColor f (x+t)‖ ≤ f x
  rw [Real.norm_eq_abs]
  by_cases hy : x+t ∈ Icc (0 : ℝ) 2
  · simp only [otherColor, indicator_of_mem hy]
    rw [abs_of_nonneg (mul_nonneg h.1 (sub_nonneg.mpr (hb _).2))]
    exact mul_le_of_le_one_right h.1 (by linarith [(hb (x+t)).1])
  · simp [otherColor,hy,h.1]

private theorem pair_integral {f : ℝ → ℝ} (hm : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (t : ℝ) :
    Integrable (fun x => pairMass f x (x+t)) ∧
    (∫ x, pairMass f x (x+t)) = correlation f t + correlation f (-t) := by
  have h1 := product_integrable hm hs hb t
  have h2 := (product_integrable hm hs hb (-t)).comp_add_right t
  have he (x : ℝ) : x+t + -t = x := by ring
  simp only [he] at h2
  refine ⟨h1.add h2, ?_⟩
  unfold pairMass correlation
  rw [integral_add h1 h2]
  congr 1
  simpa only [he] using
    (integral_add_right_eq_self (μ := volume) (fun y => f y * otherColor f (y + -t)) t)

/-- Twice the symmetrized overlap is subadditive on nonnegative shifts. -/
theorem symmetric_lag_subadditive {f : ℝ → ℝ} (hm : Measurable f)
    (hs : Function.support f ⊆ Icc 0 2) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) :
    correlation f (s+t) + correlation f (-(s+t)) ≤
      (correlation f s + correlation f (-s)) + (correlation f t + correlation f (-t)) := by
  obtain ⟨his,es⟩ := pair_integral hm hs hb s
  obtain ⟨hit,et⟩ := pair_integral hm hs hb t
  obtain ⟨hi,est⟩ := pair_integral hm hs hb (s+t)
  rw [← es, ← et, ← est, ← integral_add_right_eq_self (fun x => pairMass f x (x+t)) s,
    ← integral_add his (hit.comp_add_right s)]
  apply integral_mono hi (his.add (hit.comp_add_right s))
  intro x
  change pairMass f x (x+(s+t)) ≤ pairMass f x (x+s) + pairMass f (x+s) ((x+s)+t)
  rw [← add_assoc]
  exact pair_triangle hs hb (by linarith) (by linarith)

end
end MinimumOverlap
