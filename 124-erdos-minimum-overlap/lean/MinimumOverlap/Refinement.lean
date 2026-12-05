import MinimumOverlap.Smoothing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

private theorem phase_eq_interval (f : ℝ → ℝ) :
    (∫ x, f x ∂phaseMeasure) = ∫ x in (0:ℝ)..1, f x := by
  rw [phaseMeasure,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]

private theorem bounded_ii (f : ℝ → ℝ) (hf : Measurable f) {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_const (a := a) (b := b) (c := K)).mono_fun' hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall hb

/-- Split a uniform phase into equal cells, each with a fresh unit phase. -/
theorem phase_partition (f : ℝ → ℝ) (hf : Measurable f) {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K)
    (m : ℕ) (hm : 0 < m) :
    (m:ℝ) * (∫ x, f x ∂phaseMeasure) =
      ∑ i ∈ Finset.range m, ∫ x, f ((i+x)/m) ∂phaseMeasure := by
  simp_rw [phase_eq_interval]
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have onecell (i : ℕ) : (∫ x in (0:ℝ)..1, f ((i+x)/m)) =
      m * ∫ x in (i:ℝ)/m..(i+1)/m, f x := by
    have H := intervalIntegral.integral_comp_div_add (a := (0:ℝ)) (b := 1) f hm' ((i:ℝ)/m)
    simpa only [zero_div,zero_add,smul_eq_mul,add_div,add_comm (i:ℝ)] using H
  simp_rw [onecell,← Finset.mul_sum]
  have H := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => (i:ℝ)/m) (n := m) (fun k _ => bounded_ii f hf hb _ _)
  push_cast at H
  simp [H, hm']

private theorem phase_bound {f : ℝ → ℝ} {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K) :
    ‖∫ x, f x ∂phaseMeasure‖ ≤ K :=
  (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const K)
    (Filter.Eventually.of_forall hb)).trans_eq (by simp))

/-- Two independent phase partitions give the full two-index refinement identity.
A difference of coarse cell indices occurs once per ordered pair realizing it. -/
theorem smooth_refine (D : ℝ → ℝ) (hD : Measurable D) {K : ℝ} (hb : ∀ t, ‖D t‖ ≤ K)
    (m : ℕ) (hm : 0 < m) (d j : ℝ) :
    (m:ℝ)^2 * smoothLag D (m*d) j = ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range m,
      smoothLag D d (m*j+i-k) := by
  let F (u v : ℝ) := D ((m*d)*(j+u-v))
  have hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2) :=
    hD.comp (measurable_const.mul ((measurable_const.add measurable_fst).sub measurable_snd))
  let G (i k : ℕ) (u : ℝ) := phaseMean D d (m*j+i-k) u
  have hG (i k : ℕ) : Integrable (G i k) phaseMeasure := by
    have h : Measurable (fun p : ℝ × ℝ => D (d*((m*j+i-k)+p.1-p.2))) :=
      hD.comp (measurable_const.mul ((measurable_const.add measurable_fst).sub measurable_snd))
    apply (integrable_const K).mono' (h.stronglyMeasurable.integral_prod_right' (ν := phaseMeasure)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun _ => phase_bound fun _ => hb _
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have inner (i : ℕ) (u : ℝ) : (m:ℝ) * (∫ v, F ((i+u)/m) v ∂phaseMeasure) =
      ∑ k ∈ Finset.range m, G i k u := by
    rw [phase_partition (F ((i+u)/m)) (hF.comp (measurable_prodMk_left (x := ((i+u)/m))))
      (fun _ => hb _) m hm]
    apply Finset.sum_congr rfl
    intro k _
    apply integral_congr_ae
    filter_upwards with v
    dsimp [F,G,phaseMean]
    congr 1
    field_simp
    ring
  have outer := phase_partition (fun u => ∫ v, F u v ∂phaseMeasure)
    (hF.stronglyMeasurable.integral_prod_right' (ν := phaseMeasure)).measurable
    (fun _ => phase_bound (fun _ => hb _)) m hm
  change (m:ℝ)^2 * (∫ u, ∫ v, F u v ∂phaseMeasure ∂phaseMeasure) = _
  rw [pow_two,mul_assoc,outer,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  simp_rw [inner]
  exact integral_finsetSum _ (fun k _ => hG i k)

end
end MinimumOverlap
