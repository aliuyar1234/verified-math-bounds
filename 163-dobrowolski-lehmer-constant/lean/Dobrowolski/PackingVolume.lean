import Dobrowolski.TracePacking
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Dobrowolski

open Finset MeasureTheory Real Set Metric
open scoped ENNReal

/-- Integrating the colored Blichfeldt inequality over one lattice cell. -/
theorem blichfeldt_lattice_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (G : AddSubgroup E) [Countable G]
    {μ : Measure E} [VAddInvariantMeasure G E μ] {F : Set E}
    (hF : IsAddFundamentalDomain G F μ) (e : Finset G) (hs : ∀ a ∈ e, -a ∈ e)
    {D : ℝ} (hD : 0 < D) (hsep : ∀ g : G, g ≠ 0 → g ∉ e → D ≤ ‖(g:E)‖) :
    ∫⁻ x : E, ENNReal.ofReal (max 0 (1-2*‖x‖^2/D^2)) ∂μ ≤
      ENNReal.ofReal ((e.card:ℝ)+1)*μ F := by
  apply packing_fundamental_domain hF _ (by fun_prop)
  intro x s
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left _ _)]
  apply ENNReal.ofReal_le_ofReal
  apply colored_blichfeldt_weight_sum e s hs (fun g => (g:E)+x) hD
  intro i _ j _ hij h
  simpa only [add_sub_add_right_eq_sub, AddSubgroup.coe_sub] using hsep (i-j) (sub_ne_zero.mpr hij) h

/-- If every separated subset of a radius-R ball has at most A points,
coloring costs a multiplicative factor of at most the number of colors. -/
theorem ball_lattice_volume {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (G : AddSubgroup E) [Countable G] {μ : Measure E} [VAddInvariantMeasure G E μ] {F : Set E}
    (hF : IsAddFundamentalDomain G F μ) (e : Finset G) (hs : ∀ a ∈ e, -a ∈ e)
    {D R : ℝ} (A : ℕ) (hsep : ∀ g : G, g ≠ 0 → g ∉ e → D ≤ ‖(g:E)‖)
    (hball : ∀ x : E, ∀ s : Finset G, (∀ g ∈ s, ‖(g:E)+x‖ ≤ R) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → D ≤ ‖(i:E)-j‖) → s.card ≤ A) :
    μ (closedBall (0:E) R) ≤ ((e.card+1)*A:ℕ)*μ F := by
  classical
  obtain ⟨c,hc⟩ := color_exceptional_differences e hs
  let B := closedBall (0:E) R
  let w := B.indicator (fun _ : E => (1:ℝ≥0∞))
  have hi : ∫⁻ x, w x ∂μ = μ B := by simp [w,B, lintegral_indicator measurableSet_closedBall]
  rw [← hi]
  apply packing_fundamental_domain hF _ (measurable_const.indicator measurableSet_closedBall)
  intro x s
  let t := s.filter (fun g : G => ‖(g:E)+x‖ ≤ R)
  have he : ∑ g ∈ s, w (g +ᵥ x) = (t.card:ℝ≥0∞) := by
    change ∑ g ∈ s, (B.indicator (fun _ => (1:ℝ≥0∞))) ((g:E)+x) = _
    simp [B, Set.indicator, t]
  rw [he]
  exact_mod_cast (show t.card ≤ (e.card+1)*A by
    rw [card_eq_sum_card_fiberwise (s := t) (t := univ) (f := c) (fun _ _ => mem_univ _)]
    calc _ ≤ ∑ _ : Fin (e.card+1), A := by
               apply sum_le_sum
               intro k _
               apply hball x
               · intro g hg
                 exact (mem_filter.mp (mem_filter.mp hg).1).2
               · intro i hi j hj hij
                 apply hsep (i-j) (sub_ne_zero.mpr hij)
                 exact fun h => hc i j hij h ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
         _ = _ := by simp)

private theorem radial_integral {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    ∫ y in Ioi (0:ℝ), y^(n-1)*max 0 (1-y^2/R^2) = 2*R^n/((n:ℝ)*(n+2)) := by
  have he : (∫ y in Ioi (0:ℝ), y^(n-1)*max 0 (1-y^2/R^2)) =
      ∫ y in Ioi (0:ℝ), (Iio R).indicator (fun z => z^(n-1)-z^(n+1)/R^2) y := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' := mem_Ioi.mp hy
    have hpow : y^(n+1) = y^(n-1)*y^2 := by rw [← pow_add]; congr 1; omega
    change y^(n-1)*max 0 (1-y^2/R^2) = _
    by_cases h : y < R
    · have hpos : 0 ≤ 1-y^2/R^2 := by
        apply sub_nonneg.mpr
        exact (div_le_one (by positivity)).mpr (pow_le_pow_left₀ hy'.le h.le 2)
      rw [Set.indicator_of_mem (show y ∈ Iio R from h), max_eq_right hpos, hpow]
      ring
    · have hneg : 1-y^2/R^2 ≤ 0 := by
        apply sub_nonpos.mpr
        exact (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hR.le (le_of_not_gt h) 2)
      rw [Set.indicator_of_notMem (show y ∉ Iio R from h),max_eq_left hneg,mul_zero]
  rw [he,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le,intervalIntegral.integral_sub,
    intervalIntegral.integral_div,integral_pow,integral_pow]
  · have hn1 : n-1+1 = n := by omega
    rw [hn1, zero_pow hn.ne', zero_pow (by omega : n+1+1 ≠ 0)]
    simp only [sub_zero, Nat.cast_add, Nat.cast_one, pow_succ]
    have hc : (n-1:ℕ)+1=n := by omega
    have hcast : ((n-1:ℕ):ℝ)+1=n := by exact_mod_cast hc
    rw [hcast]
    have hne : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · exact (continuous_pow _).intervalIntegrable ..
  · exact ((continuous_pow _).div_const _).intervalIntegrable ..

/-- The integral of Blichfeldt's radial weight in any positive dimension. -/
theorem blichfeldt_radial_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) :
    ∫ x : E, max 0 (1-‖x‖^2/R^2) ∂μ =
      μ.real (ball (0:E) 1) * R^(Module.finrank ℝ E) / (1+(Module.finrank ℝ E:ℝ)/2) := by
  rw [integral_fun_norm_addHaar μ (fun y : ℝ => max 0 (1-y^2/R^2))]
  simp only [nsmul_eq_mul, smul_eq_mul,radial_integral Module.finrank_pos hR]
  have h : (0:ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  field_simp
  ring

/-- The Blichfeldt covolume bound with the exact color loss and the volume
of the Euclidean unit ball. -/
theorem blichfeldt_covolume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (G : AddSubgroup E) [Countable G] {μ : Measure E} [μ.IsAddHaarMeasure]
    [VAddInvariantMeasure G E μ] {F : Set E} (hF : IsAddFundamentalDomain G F μ)
    (e : Finset G) (hs : ∀ a ∈ e, -a ∈ e) {D : ℝ} (hD : 0 < D)
    (hsep : ∀ g : G, g ≠ 0 → g ∉ e → D ≤ ‖(g:E)‖) :
    ENNReal.ofReal (μ.real (ball (0:E) 1) * (D/sqrt 2)^(Module.finrank ℝ E) /
      (1+(Module.finrank ℝ E:ℝ)/2)) ≤ ENNReal.ofReal ((e.card:ℝ)+1)*μ F := by
  let R := D/sqrt 2
  have hR : 0 < R := div_pos hD (Real.sqrt_pos.mpr (by norm_num))
  let w (x : E) := max 0 (1-‖x‖^2/R^2)
  have he : ∫ x, w x ∂μ = _ := blichfeldt_radial_volume μ hR
  change ENNReal.ofReal (μ.real (ball (0:E) 1)*R^(_ : ℕ)/(1+(Module.finrank ℝ E:ℝ)/2)) ≤ _
  rw [← he]
  have hib : ENNReal.ofReal (∫ x, w x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (w x) ∂μ := by
    by_cases h : Integrable w μ
    · exact (ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall
        (fun x => le_max_left 0 (1-‖x‖^2/R^2)))).le
    · simp [integral_undef h]
  apply hib.trans
  have hw (x : E) : w x = max 0 (1-2*‖x‖^2/D^2) := by
    dsimp [w,R]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    congr 2
    field_simp
  simp_rw [hw]
  exact blichfeldt_lattice_integral G hF e hs hD hsep

end Dobrowolski
