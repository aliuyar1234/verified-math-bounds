import MinimumOverlap.Residuals.Leaf0
import MinimumOverlap.Residuals.Leaf1
import MinimumOverlap.Residuals.Leaf2
import MinimumOverlap.Residuals.Leaf3
import MinimumOverlap.Residuals.Leaf4
import MinimumOverlap.Residuals.Leaf5
import MinimumOverlap.Residuals.Leaf6
import MinimumOverlap.Residuals.Leaf7
import MinimumOverlap.Residuals.Leaf8
import MinimumOverlap.Residuals.Leaf9
import MinimumOverlap.Residuals.Leaf10
import MinimumOverlap.Residuals.Leaf11
import MinimumOverlap.Residuals.Leaf12
import MinimumOverlap.Residuals.Leaf13
import MinimumOverlap.Residuals.Leaf14
import MinimumOverlap.Residuals.Leaf15
import MinimumOverlap.Residuals.Leaf16
import MinimumOverlap.Residuals.Leaf17
import MinimumOverlap.Residuals.Leaf18
import MinimumOverlap.BindingClosure
import MinimumOverlap.TunedClosure
import MinimumOverlap.SourceCover
import MinimumOverlap.Normalization
import MinimumOverlap.Lift

open MeasureTheory Set
namespace MinimumOverlap
open Certificate
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem half_bound (f : ℝ → ℝ) (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0≤f x ∧ f x≤1) (hm : (∫ x, f x)=1) (hl : 0≤firstMoment f) (hu : firstMoment f≤1)
    (M : ℝ) (cap : ∀ t, correlation f t≤M) : (380635951724713:ℝ)/10^15 ≤ M := by
  apply R2.source_cover hl hu
  · exact fun a b => Source0.binding_bound Source0.physical_residual hf hs hb hm a b M cap
  · exact fun a b => Source1.tuned_bound Source1.physical_residual hf hs hb hm a b M cap
  · exact fun a b => Source2.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source3.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source4.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source5.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source6.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source7.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source8.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source9.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source10.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source11.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source12.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source13.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source14.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source15.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source16.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source17.outer_bound hf hs hb hm a b M cap
  · exact fun a b => Source18.outer_bound hf hs hb hm a b M cap

theorem continuous_lower_bound
    (f : ℝ → ℝ) (hf : Measurable f) (hsupp : Function.support f ⊆ Set.Icc (0 : ℝ) 2)
    (hrange : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hmass : (∫ x, f x) = 1)
    (M : ℝ) (hM : ∀ t : ℝ, (∫ x, f x * (Set.Icc (0 : ℝ) 2).indicator (fun y => 1 - f y) (x + t)) ≤ M) :
    (380635951724713 : ℝ) / 10^15 ≤ M :=
  bound_of_nonnegative_moment _ half_bound hf hsupp hrange hmass M hM

theorem discrete_lower_bound
    {n : ℕ} (hn : 0 < n) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (2 * n)) (hcard : A.card = n) :
    ∃ k : ℤ, ((380635951724713 : ℝ) / 10^15) * n ≤
      ((A.filter (fun (a : ℕ) =>
        (a : ℤ) + k ∈ (Finset.Icc 1 (2 * n) \ A).image (fun b : ℕ => (b : ℤ)))).card : ℝ) :=
  discrete_nat_of_continuous _ continuous_lower_bound hn A hA hcard

end
end MinimumOverlap
