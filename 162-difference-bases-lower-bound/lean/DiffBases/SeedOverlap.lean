import DiffBases.ProjectedCaps
import DiffBases.SeedProjection
import DiffBases.ArcSoundness

open MeasureTheory Set Real

namespace DiffBases.Certificate

private theorem overlap_curves : lineBranches.all (fun b ↦ b.1.overlap.all (fun q ↦ 0 ≤ q.curve))=true := by decide +kernel

/-- All encoded overlap subtractions bound the mass of the actual distant
set after spending the mandatory contribution of the maximizing seed. -/
theorem seed_overlap_bound {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x = 1) (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), 4000000/9737931 ≤ correlation f z)
    (j : Fin 50) (hz : amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (795527230409/125000000000000000))
    {c r p ρ : ℝ} (S : SeedState ((densityLaw f).map (centeredCoordinate shortPeriod c)) r p)
    (hr : r ≤ 15/100) (hρ : ρ ≤ 15/1000) {a v : ℤ} (ha : 0 ≤ a) (hmass : decode a ≤ S.mass)
    (hv : S.variance ≤ decode v) (q : Overlap) (hq : q ∈ (lineEntry j).1.overlap) :
    (densityLaw f).real {y : ℝ | shortPeriod-1-ρ ≤ |centeredCoordinate shortPeriod c y|} ≤ decode (overlapBound q a v) := by
  let μ := densityLaw f
  let T := centeredCoordinate shortPeriod c
  let B := centeredArc shortPeriod c r
  let J := {x : ℝ | shortPeriod-1-ρ ≤ |T x|}
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  have C := List.all_eq_true.mp overlap_curves _ (List.getElem_mem (l:=lineBranches) (n:=j.val) (line_metadata.1.symm ▸ j.isLt))
  have hK : 0 ≤ q.curve := of_decide_eq_true (List.all_eq_true.mp C q hq)
  obtain ⟨hA,_,hV⟩ := seed_projection S
  have cost := line_overlap_law hf hint hnn hi floor j hz q hq c hr hρ
  have hL : 0 < shortPeriod := div_pos (by positivity) trialFrequency_pos
  have hi2 : IntegrableOn (fun x ↦ (T x)^2) B μ := by simpa [T] using (coordinate_moments μ hL c 0).2.integrableOn (s:=B)
  let K := decode q.curve
  let t := decode q.atZero
  let g (x : ℝ) := t-K*(T x)^2
  have hg : IntegrableOn g B μ := (integrable_const t).sub (hi2.const_mul K)
  have hlo := integral_mono hg ((integrable_const (0:ℝ)).sup hg) (fun x ↦ le_max_right 0 (g x))
  have hn : 0 ≤ ∫ x in B, max 0 (g x) ∂μ := integral_nonneg (fun _ ↦ le_max_left _ _)
  have hbase : (∫ x in B, g x ∂μ) = S.mass*(t-K*S.variance) := by
    unfold g
    rw [integral_sub (integrable_const _) (hi2.const_mul _),setIntegral_const,smul_eq_mul,integral_const_mul,
      show μ.real B = S.mass from hA,show (∫ x in B, (T x)^2 ∂μ)=S.mass*S.variance from hV]
    ring
  change (∫ x in B, g x ∂μ) ≤ ∫ x in B, max 0 (g x) ∂μ at hlo
  rw [hbase] at hlo
  have H := max_le hn hlo
  rw [← mul_zero S.mass,← mul_max_of_nonneg _ _ S.mass_pos.le] at H
  simp only [mul_zero] at H
  change μ.real J + (∫ x in B, max 0 (g x) ∂μ) ≤ decode q.upper at cost
  apply overlapBound_sound q a v ha hmass hv hK
  change μ.real J ≤ decode q.upper-S.mass*max 0 (t-K*S.variance)
  linarith

end DiffBases.Certificate
