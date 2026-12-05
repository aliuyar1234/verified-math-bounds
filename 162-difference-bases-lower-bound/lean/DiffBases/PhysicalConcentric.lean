import DiffBases.ArcLaws
import DiffBases.SeedProjection
import DiffBases.ConcentricSoundness

open MeasureTheory Set Real

namespace DiffBases.Certificate

/-- Within the outer ball, the annulus contributes at least its mass
times the smallest quadratic height. The seed retains its actual variance. -/
theorem concentric_cost {μ : Measure ℝ} [IsFiniteMeasure μ] {L c r p s κ U : ℝ} (hL : 0 < L)
    (S : SeedState (μ.map (centeredCoordinate L c)) r p) (hrs : r ≤ s) (hκ : 0 ≤ κ)
    (test : μ.real (centeredArc L c s)-κ*(∫ x in centeredArc L c s, (centeredCoordinate L c x)^2 ∂μ) ≤ U) :
    S.mass*(1-κ*S.variance)+(μ.real (centeredArc L c s)-S.mass)*(1-κ*s^2) ≤ U := by
  let I := centeredArc L c r
  let B := centeredArc L c s
  let T (x : ℝ) := (centeredCoordinate L c x)^2
  obtain ⟨hA,_,hV⟩ := seed_projection S
  have inc : I ⊆ B := fun _ h ↦ le_trans h hrs
  have hI := centeredArc_measurable L c r
  have hB := centeredArc_measurable L c s
  have hi : IntegrableOn T B μ := by simpa [T] using (coordinate_moments μ hL c 0).2.integrableOn (s:=B)
  have H := integral_mono_ae (hi.mono_set (sdiff_subset (s:=B) (t:=I))) (integrable_const (s^2)) (by
    filter_upwards [ae_restrict_mem (hB.diff hI)] with x hx
    have hh : |centeredCoordinate L c x| ≤ s := hx.1
    simpa [T,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2)
  rw [setIntegral_const,smul_eq_mul,measureReal_sdiff inc hI,setIntegral_sdiff hI hi inc,hA,hV] at H
  change μ.real B-κ*(∫ x in B, T x ∂μ) ≤ U at test
  linarith [mul_le_mul_of_nonneg_left H hκ]

/-- Supply the physical costs for the fixed-point concentric routine.
For the two-period case it only uses the two harmonic costs. -/
theorem physical_concentric {μ : Measure ℝ} [IsFiniteMeasure μ] {i : Inputs} {L c p : ℝ} {a v s : ℤ}
    (S : SeedState (μ.map (centeredCoordinate L c)) (decode i.radius) p)
    (hL : 0 < L) (hrs : decode i.radius ≤ decode s)
    (ha : 0 ≤ a) (hA : decode a ≤ S.mass) (hv : S.variance ≤ decode v)
    (harc : μ.real (centeredArc L c (decode s)) ≤ decode (arc i s))
    (hK : ∀ q ∈ CandidateKernels i s, 0 ≤ q.curve ∧
      μ.real (centeredArc L c (decode s))-decode q.curve*
        (∫ x in centeredArc L c (decode s), (centeredCoordinate L c x)^2 ∂μ) ≤ decode q.upper) :
    μ.real (centeredArc L c (decode s)) ≤ decode (concentric i a v s) := by
  obtain ⟨hbase,_,_⟩ := seed_projection S
  have hinc : centeredArc L c (decode i.radius) ⊆ centeredArc L c (decode s) := fun _ h ↦ le_trans h hrs
  apply concentric_sound i a v s ha hA hv (hbase.symm.trans_le (measureReal_mono hinc)) harc
  intro q hq
  obtain ⟨hk,H⟩ := hK q hq
  exact ⟨hk,concentric_cost hL S hrs (by unfold decode unit; positivity) H⟩

end DiffBases.Certificate
