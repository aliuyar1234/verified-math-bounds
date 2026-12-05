import DiffBases.ArcLaws
import DiffBases.PrunedOverlap
import DiffBases.PeriodicOverlap

open MeasureTheory Set Real

namespace DiffBases.Certificate

open DiffBases.KernelGrid DiffBases.KernelGrid.Data

/-- All nine encoded overlap budgets apply to the same seed and distant set. -/
theorem line_overlap_law {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 4000000/9737931 ≤ correlation f t)
    (j : Fin 50) (hz : amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (795527230409/125000000000000000))
    (p : Overlap) (hp : p ∈ (lineEntry j).1.overlap)
    (c : ℝ) {r ρ : ℝ} (hr : r ≤ 15/100) (hρ : ρ ≤ 15/1000) :
    let T := centeredCoordinate shortPeriod c
    let B := centeredArc shortPeriod c r
    let J := {x : ℝ | shortPeriod-1-ρ ≤ |T x|}
    (densityLaw f).real J + ∫ x in B, max 0 (decode p.atZero-decode p.curve*(T x)^2) ∂densityLaw f ≤ decode p.upper := by
  let ks := (lineEntry j).1.overlap
  have hall : p ∈ ks.take 3 ++ ks.drop 3 := by rw [List.take_append_drop]; exact hp
  rcases List.mem_append.mp hall with h | h
  · exact periodic_overlap_integral hf hint hnn hi hfloor j hz p h c hr hρ
  obtain ⟨len,encs⟩ := line_overlap_enclosures j
  obtain ⟨n,hn,heq⟩ := List.getElem_of_mem h
  have hn6 : n < 6 := by change n < (ks.drop 3).length at hn; rw [List.length_drop,show ks.length=9 from len] at hn; exact hn
  let b : Fin 6 := ⟨n,hn6⟩
  have hin : (overlapAt b,p) ∈ overlapFamily.zip (ks.drop 3) := by
    have hw : n < (overlapFamily.zip (ks.drop 3)).length := by
      rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hn6,hn⟩
    have H := List.getElem_mem (l:=overlapFamily.zip (ks.drop 3)) (n:=n) hw
    rw [List.getElem_zip] at H
    rw [← heq]
    exact H
  have enc := encs _ hin
  let q := (overlapAt b).1
  change OverlapEnclosure q p lineU at enc
  let T := centeredCoordinate shortPeriod c
  let B := centeredArc shortPeriod c r
  let J := {x : ℝ | shortPeriod-1-ρ ≤ |T x|}
  let μ := densityLaw f
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  have hL : 0 < shortPeriod := div_pos (by positivity) trialFrequency_pos
  have hsq : IntegrableOn (fun x ↦ (T x)^2) B μ := by simpa [T] using (coordinate_moments μ hL c 0).2.integrableOn (s:=B)
  have int (a k : ℝ) : IntegrableOn (fun x ↦ max 0 (a-k*(T x)^2)) B μ :=
    (integrable_const (0:ℝ)).sup ((integrable_const a).sub (hsq.const_mul k))
  have hl := integral_mono (int (decode p.atZero) (decode p.curve)) (int (q.atZero:ℝ) (q.curvature:ℝ))
    (fun x ↦ max_le_max_left 0 (sub_le_sub enc.atZero (mul_le_mul_of_nonneg_right enc.curve (sq_nonneg (T x)))))
  have H := pruned_overlap_integral hf hint hnn hi hfloor b c hr hρ
  change μ.real J + (∫ x in B, max 0 ((q.atZero:ℝ)-(q.curvature:ℝ)*(T x)^2) ∂μ) ≤ _ at H
  exact ((add_le_add le_rfl hl).trans H).trans enc.integral

/-- The nonharmonic local cap in the unrestricted table holds at every
allowed arc center and displacement. -/
theorem line_local_law {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 4000000/9737931 ≤ correlation f t)
    (j : Fin 50) (p : Cap) (hp : p ∈ (lineEntry j).1.localCaps)
    {c s b : ℝ} (hs : s ≤ 15/100) (hb : |b| ≤ s) :
    let B := centeredArc shortPeriod c s
    (densityLaw f).real B-decode p.curve*(∫ x in B, (centeredCoordinate shortPeriod c x-b)^2 ∂densityLaw f) ≤ decode p.upper := by
  let μ := densityLaw f
  let B := centeredArc shortPeriod c s
  let Y (x : ℝ) := (centeredCoordinate shortPeriod c x-b)^2
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  have hL : 0 < shortPeriod := div_pos (by positivity) trialFrequency_pos
  have hy : IntegrableOn Y B μ := (coordinate_moments μ hL c b).2.integrableOn
  have hn : 0 ≤ ∫ x in B, Y x ∂μ := integral_nonneg (fun _ ↦ sq_nonneg _)
  have H := pruned_arc_integral hf hint hnn hi hfloor (c:=c) hs hb
  change (∫ x in B, 1-(pruned.curvature:ℝ)*Y x ∂μ) ≤ _ at H
  rw [integral_sub (integrable_const _) (hy.const_mul _),setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at H
  have E := (line_pruned_enclosure j).2 _ hp
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right E.curve hn) _).trans (H.trans E.integral)

end DiffBases.Certificate
