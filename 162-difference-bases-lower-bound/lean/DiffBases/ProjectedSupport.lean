import DiffBases.ArcLaws

open MeasureTheory Set Real

namespace DiffBases.Certificate

/-- Restricted physical supports do not split across two lifts of this arc.
Consequently the barycenter of the physical portion is a permissible center
for one of the twenty-five position kernels. -/
theorem diameter_local_law {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) (hs : Function.support f ⊆ Icc (0:ℝ) (1001/1000))
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 10000/24347 ≤ correlation f t) (j : Fin 50)
    (hz : amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (11949294500179/125000000000000000))
    {c s b : ℝ} (hsmall : s ≤ 15/100)
    (hpos : 0 < (densityLaw f).real (centeredArc (2*shortPeriod) c s))
    (hmean : ∫ x in centeredArc (2*shortPeriod) c s, centeredCoordinate (2*shortPeriod) c x-b ∂densityLaw f = 0) :
    let B := centeredArc (2*shortPeriod) c s
    ∃ k ∈ (diameterEntry j).1.localCaps,
      (densityLaw f).real B-decode k.curve*(∫ x in B, (centeredCoordinate (2*shortPeriod) c x-b)^2 ∂densityLaw f) ≤ decode k.upper := by
  let L := 2*shortPeriod
  let B := centeredArc L c s
  let T := centeredCoordinate L c
  let μ := densityLaw f
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  have hw : 1398/1000 < shortPeriod := by unfold shortPeriod; linarith [trialPeriod.1]
  have hL : 0 < L := by dsimp [L]; linarith
  have hgap : 1001/1000+2*s < L := by dsimp [L]; linarith
  have hB := centeredArc_measurable L c s
  have hall : ∀ᵐ x ∂μ.restrict B, x ∈ Icc (0:ℝ) (1001/1000) := ae_restrict_of_ae (density_supported hs)
  have hn : μ B ≠ 0 := by intro h; change 0 < (μ B).toReal at hpos; simp [h] at hpos
  obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn hall
  let u := y-T y+b
  have he : (fun x : ℝ ↦ x-u) =ᵐ[μ.restrict B] fun x ↦ T x-b := by
    filter_upwards [ae_restrict_mem hB,hall] with x hx hx'
    have hd : |x-y| ≤ 1001/1000 := abs_le.mpr ⟨by linarith [hx'.1,hy'.2],by linarith [hx'.2,hy'.1]⟩
    have H := equal_arc_lift hL hgap (show |T x| ≤ s from hx) (show |T y| ≤ s from hy) hd
    change x-y=T x-T y at H
    dsimp [u]; linarith
  have he2 := he.pow_const 2
  obtain ⟨hy1,hy2⟩ := coordinate_moments μ hL c b
  have h1 : IntegrableOn (fun x : ℝ ↦ x-u) B μ := hy1.integrableOn.congr he.symm
  have h2 : IntegrableOn (fun x : ℝ ↦ (x-u)^2) B μ := hy2.integrableOn.congr he2.symm
  have hm : (∫ x in B, x-u ∂μ)=0 := (integral_congr_ae he).trans hmean
  have hlow := integral_mono_ae (integrable_const (-u)) h1 (hall.mono fun x hx ↦ show -u ≤ x-u by linarith [hx.1])
  have hhigh := integral_mono_ae h1 (integrable_const (1001/1000-u)) (hall.mono fun x hx ↦ show x-u ≤ _ by linarith [hx.2])
  rw [hm,setIntegral_const,smul_eq_mul] at hlow hhigh
  change 0 < μ.real B at hpos
  have hu : u ∈ Icc (0:ℝ) (1001/1000) := ⟨by linarith [nonpos_of_mul_nonpos_right hlow hpos],
    by linarith [nonneg_of_mul_nonneg_right hhigh hpos]⟩
  obtain ⟨k,hk,hk'⟩ := support_local_cap hf hint hnn hi hs hfloor j hz hu h1 h2 hm
  refine ⟨k,hk,?_⟩
  rw [show (∫ x in B, (T x-b)^2 ∂μ) = ∫ x in B, (x-u)^2 ∂μ from integral_congr_ae he2.symm]
  exact hk'

end DiffBases.Certificate
