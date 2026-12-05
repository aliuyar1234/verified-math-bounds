import AmbidextrousSofa.Slices
import AmbidextrousSofa.LossBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace AmbidextrousSofa.Slices
open Set MeasureTheory

private theorem extrema_bounds {s : Set Plane} (hs : IsCompact s) {z : ℝ}
    (proj : Prod.fst '' s = Icc 0 1) (box : ∀ p ∈ s, p.2 ∈ Icc 0 z)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ lower s x ∧ lower s x ≤ upper s x ∧ upper s x ≤ z := by
  obtain ⟨hl,hu⟩ := extrema_mem hs (proj.symm ▸ hx)
  exact ⟨(box _ hl).1, ((fiber_interval hs x) hu).1, (box _ hu).2⟩

noncomputable def deficit (s : Set Plane) (z x : ℝ) : ℝ := lower s x + (z-upper s x)

theorem deficit_measurable {s : Set Plane} (hs : IsCompact s) (z : ℝ) :
    Measurable (deficit s z) := (lower_measurable hs).add (measurable_const.sub (upper_measurable hs))

theorem deficit_integrable {s : Set Plane} (hs : IsCompact s) {z : ℝ}
    (proj : Prod.fst '' s = Icc 0 1) (box : ∀ p ∈ s, p.2 ∈ Icc 0 z) :
    IntegrableOn (deficit s z) (Icc 0 1) := by
  apply (integrable_const z (μ:=volume.restrict (Icc (0:ℝ) 1))).mono'
    (deficit_measurable hs z).aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards with x hx
  obtain ⟨ha,hb,hc⟩ := extrema_bounds hs proj box hx
  rw [Real.norm_eq_abs,abs_le,deficit]
  constructor <;> linarith

theorem deficit_area {s : Set Plane} (hs : IsCompact s) {z : ℝ}
    (proj : Prod.fst '' s = Icc 0 1) (box : ∀ p ∈ s, p.2 ∈ Icc 0 z) :
    (volume s).toReal + (∫ x in Icc (0:ℝ) 1, deficit s z x) ≤ z := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hi := deficit_integrable hs proj box
  have hh : Integrable (fun x => z-deficit s z x) μ := (integrable_const z).sub hi
  have hn : 0 ≤ᵐ[μ] (fun x => z-deficit s z x) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards with x hx
    dsimp [deficit]
    linarith [(extrema_bounds hs proj box hx).2.1]
  have hu := integrated_slice_bound hs proj.subset
  have he (x : ℝ) : upper s x-lower s x = z-deficit s z x := by unfold deficit; ring
  simp_rw [he] at hu
  change _ ≤ ∫⁻ x, ENNReal.ofReal (z-deficit s z x) ∂μ at hu
  rw [← ofReal_integral_eq_lintegral_ofReal hh hn] at hu
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn), integral_sub (integrable_const z) hi] at hr
  have hz : (∫ _ : ℝ, z ∂μ) = z := by
    change (∫ _ in Icc (0:ℝ) 1, z) = z
    simp [Measure.real,Real.volume_Icc]
  rw [hz] at hr
  exact (le_sub_iff_add_le.mp hr)

noncomputable def cellAverage (f : ℝ → ℝ) (n i : ℕ) : ℝ :=
  (n:ℝ)*(∫ x in (i:ℝ)/n..((i:ℝ)+1)/n, f x)

theorem cellAverage_sum {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (hi : IntegrableOn f (Icc 0 1)) :
    (∑ i ∈ Finset.range n, cellAverage f n i)/(n:ℝ) = ∫ x in Icc (0:ℝ) 1, f x := by
  let a := fun k : ℕ => (k:ℝ)/n
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hj (k : ℕ) (hk : k < n) : IntervalIntegrable f volume (a k) (a (k+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by dsimp [a]; gcongr; omega)]
    apply hi.mono_set
    intro x hx
    exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hp.le) hx.1.le, hx.2.trans
      ((div_le_one hp).mpr (by exact_mod_cast hk))⟩
  have h := intervalIntegral.sum_integral_adjacent_intervals hj
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a n = 1 := by simp [a, hp.ne']
  rw [h0,h1,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at h
  simp only [cellAverage, ← Finset.mul_sum]
  rw [mul_div_cancel_left₀ _ hp.ne', ← h]
  apply Finset.sum_congr rfl
  intro i _
  simp [a]

theorem averaged_deficit_row {s : Set Plane} (hs : IsCompact s) {z T : ℝ}
    (proj : Prod.fst '' s = Icc 0 1) (box : ∀ p ∈ s, p.2 ∈ Icc 0 z)
    (hT : 0 ≤ T) (large : T*z^2 ≤ (volume s).toReal) {n : ℕ} (hn : 0 < n) (v : ℝ) :
    (2*T*v-1)*z+(∑ i ∈ Finset.range n, cellAverage (deficit s z) n i)/(n:ℝ) ≤ T*v^2 := by
  rw [cellAverage_sum hn (deficit_integrable hs proj box)]
  apply area_tangent hT
  linarith [deficit_area hs proj box]

end AmbidextrousSofa.Slices
