import Polya.PlanarTrace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Polya
open Set Filter Topology MeasureTheory intervalIntegral

/-- The planar Weyl law N(t)/t → w bounds the normalized first Riesz
mean. A single affine majorant covers the entire positive half-line. -/
theorem planar_weyl_majorant (N : ℝ → ℝ) (mono : Monotone N) (positive : ∀ t, 0≤N t)
    {w : ℝ} (hw : 0≤w) (weyl : Tendsto (fun t=>N t/t) atTop (𝓝 w))
    {ε : ℝ} (hε : 0<ε) : ∃ B, ∀ R : ℝ, 0≤R →
      (∫ t in (0:ℝ)..R, N t) ≤ B*R+(w+ε)*R^2/2 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (weyl.eventually (Iio_mem_nhds (show w<w+ε by linarith)))
  let t₀ := max T 1
  let B := N t₀
  refine ⟨B,fun R hR => ?_⟩
  have major (t : ℝ) (ht : 0≤t) : N t ≤ B+(w+ε)*t := by
    rcases le_total t t₀ with h|h
    · exact (mono h).trans (le_add_of_nonneg_right (mul_nonneg (by linarith) ht))
    · have p : 0<t := zero_lt_one.trans_le ((le_max_right ..).trans h)
      have bound := (div_lt_iff₀ p).mp (hT t ((le_max_left ..).trans h))
      linarith [positive t₀]
  have cont : Continuous (fun t : ℝ=>B+(w+ε)*t) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ:=volume) hR mono.intervalIntegrable (cont.intervalIntegrable 0 R)
    (fun t ht=>major t ht.1)
  apply h.trans_eq
  rw [intervalIntegral.integral_add intervalIntegrable_const ((show Continuous (fun t : ℝ=>(w+ε)*t) by fun_prop).intervalIntegrable 0 R),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
  simp [smul_eq_mul]; ring

/-- The diagonal trace bound from the counting-function Weyl asymptotic
and the cut-level commutator inequality. The right side in the physical
normalization is V/π. -/
theorem planar_weyl_trace {I : Type*} [Fintype I] (x a : I → ℝ) (N : ℝ → ℝ)
    (mono : Monotone N) (positive : ∀ t, 0≤N t)
    {w : ℝ} (hw : 0≤w) (weyl : Tendsto (fun t=>N t/t) atTop (𝓝 w))
    (cut : ∀ᶠ (R : ℕ) in atTop, ∑ i, (1-x i/(R:ℝ))*a i ≤
      8/(R:ℝ)^2*∫ t in (0:ℝ)..(R:ℝ), N t) : ∑ i, a i ≤ 4*w := by
  by_contra! h
  let ε := (∑ i, a i - 4*w)/8
  have hp : 0<ε := by dsimp [ε]; linarith
  obtain ⟨B,bound⟩ := planar_weyl_majorant N mono positive hw weyl hp
  have z : Tendsto (fun R : ℕ => ((R:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun R : ℕ=>8*B*((R:ℝ))⁻¹+4*(w+ε)) atTop (𝓝 (4*(w+ε))) := by
    simpa using (z.const_mul (8*B)).add_const (4*(w+ε))
  have endb := planar_trace_limit x a lim (by
    filter_upwards [cut,eventually_ge_atTop (1:ℕ)] with R hc hr
    have pr : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
    apply hc.trans
    have hh := mul_le_mul_of_nonneg_left (bound R pr.le) (by positivity : 0≤8/(R:ℝ)^2)
    convert hh using 1 <;> field_simp <;> ring)
  dsimp [ε] at endb
  linarith

end Polya

