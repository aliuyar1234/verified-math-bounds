import MinimumOverlap.Refinement
import Mathlib.Algebra.BigOperators.Intervals

open MeasureTheory
namespace MinimumOverlap
noncomputable section

/-- Count the ordered pairs of fine bins at each separation. -/
theorem sum_square_antidiagonal (w : ℕ) (hw : 0 < w) (F : ℕ → ℝ) :
    ∑ i ∈ Finset.range w, ∑ k ∈ Finset.range w, F (i+k) =
      ∑ t ∈ Finset.range (2*w-1), (min (t+1) (2*w-1-t) : ℕ) * F t := by
  have one (i : ℕ) (hi : i < w) : (∑ k ∈ Finset.range w, F (i+k)) =
      ∑ t ∈ Finset.range (2*w-1), if i ≤ t ∧ t < i+w then F t else 0 := by
    rw [← Finset.sum_filter]
    have he : (Finset.range (2*w-1)).filter (fun t => i ≤ t ∧ t < i+w) = Finset.Ico i (i+w) := by
      ext t; simp; omega
    rw [he,Finset.sum_Ico_eq_sum_range]; simp [add_comm]
  rw [Finset.sum_congr rfl (fun i hi => one i (Finset.mem_range.mp hi)),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_filter]
  have he : (Finset.range w).filter (fun i => i ≤ t ∧ t < i+w) = Finset.Ico (t+1-w) (min (t+1) w) := by
    ext i; simp; omega
  rw [he,Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
  congr 2; simp only [Finset.mem_range] at ht; omega

/-- The triangular refinement formula with one term per fine lag. -/
theorem smooth_tent (D : ℝ → ℝ) (hD : Measurable D) {K : ℝ} (hb : ∀ t, ‖D t‖ ≤ K)
    (w : ℕ) (hw : 0 < w) (d j : ℝ) : (w:ℝ)^2 * smoothLag D (w*d) j =
    ∑ t ∈ Finset.range (2*w-1), (min (t+1) (2*w-1-t) : ℕ) * smoothLag D d (w*j+t+1-w) := by
  rw [smooth_refine D hD hb w hw d j, ← sum_square_antidiagonal w hw (fun t => smoothLag D d (w*j+t+1-w))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_range_reflect (fun k : ℕ => smoothLag D d (w*j+i-k))]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  have hwk : k < w := hk
  have h : ((w-1-k:ℕ):ℝ) = (w:ℝ)-1-k := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  push_cast
  congr 1; rw [h]; ring

/-- Smoothing an even profile preserves its symmetry. -/
theorem smooth_even {D : ℝ → ℝ} (hD : Measurable D) {K : ℝ} (hb : ∀ t, ‖D t‖ ≤ K)
    (he : ∀ t, D (-t) = D t) (d j : ℝ) : smoothLag D d (-j) = smoothLag D d j := by
  let F (u v : ℝ) := D (d*(j+u-v))
  have h : Integrable (Function.uncurry F) (phaseMeasure.prod phaseMeasure) := by
    apply (integrable_const K).mono' (hD.comp (measurable_const.mul ((measurable_const.add measurable_fst).sub measurable_snd))).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun _ => hb _
  change _ = ∫ u, ∫ v, F u v ∂phaseMeasure ∂phaseMeasure
  rw [integral_integral_swap h]
  apply integral_congr_ae; filter_upwards with u
  apply integral_congr_ae; filter_upwards with v
  change D (d*(-j+u-v)) = D (d*(j+v-u))
  rw [show d*(-j+u-v) = -(d*(j+v-u)) by ring,he]

end
end MinimumOverlap
