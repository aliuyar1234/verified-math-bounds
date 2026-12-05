import Polya.Exhaustion
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Real

noncomputable section
namespace Polya
open Set Filter Topology MeasureTheory
open scoped ENNReal

theorem volume_exhaustion {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X)
    (Ω : Set X) (o : X) (hV : μ Ω ≠ ∞) :
    Tendsto (fun R : ℕ => μ.real (Ω ∩ Metric.ball o (R:ℝ))) atTop (𝓝 (μ.real Ω)) := by
  let s := fun R : ℕ => Ω ∩ Metric.ball o (R:ℝ)
  have hm : Monotone s := fun i j h x hx => ⟨hx.1,Metric.ball_subset_ball (by exact_mod_cast h) hx.2⟩
  have he : ⋃ i, s i = Ω := by
    ext x; constructor
    · intro h; obtain ⟨i,hi⟩ := mem_iUnion.mp h; exact hi.1
    · intro h; obtain ⟨i,hi⟩ := exists_nat_gt (dist x o); exact mem_iUnion.mpr ⟨i,h,hi⟩
  have h := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [he] at h
  exact (ENNReal.tendsto_toReal hV).comp h

/-- All fixed dimensional factors are absorbed into C. This gives the
finite-volume Weyl scaling directly on the increasing intersections. -/
theorem finite_measure_exhaustion {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (Ω : Set X) (o : X) (hV : μ Ω ≠ ∞) (hpos : 0 < μ.real Ω)
    {eigen : ℕ → ℝ} {limit C exponent : ℝ} (he : Tendsto eigen atTop (𝓝 limit))
    (h : ∀ᶠ (R : ℕ) in atTop, C * (μ.real (Ω ∩ Metric.ball o (R:ℝ)))^exponent ≤ eigen R) :
    C*(μ.real Ω)^exponent ≤ limit :=
  exhaustion_coefficient he ((volume_exhaustion μ Ω o hV).rpow_const (Or.inl hpos.ne')) h

end Polya
