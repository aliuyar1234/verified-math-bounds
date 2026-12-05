import DiffBases.LagMoment
import DiffBases.PrunedArc

open MeasureTheory Real Set

namespace DiffBases

/-- Pair moment about a barycenter, without normalizing the restricted law. -/
theorem finite_pair_moment (μ : Measure ℝ) [IsFiniteMeasure μ] {Y : ℝ → ℝ}
    (hi : Integrable Y μ) (hi2 : Integrable (fun x ↦ (Y x)^2) μ) (hm : ∫ x, Y x ∂μ = 0) :
    (∫ p : ℝ×ℝ, (Y p.2-Y p.1)^2 ∂μ.prod μ) = 2*μ.real univ*(∫ x, (Y x)^2 ∂μ) := by
  let c := fun _ : ℝ ↦ (1:ℝ)
  let v := fun x ↦ (Y x)^2
  have hc : Integrable c μ := integrable_const _
  have E (p : ℝ×ℝ) : (Y p.2-Y p.1)^2 = v p.1*c p.2 + c p.1*v p.2 - 2*(Y p.1*Y p.2) := by dsimp [v,c]; ring
  simp_rw [E]
  rw [integral_sub (f:=fun p : ℝ×ℝ ↦ v p.1*c p.2+c p.1*v p.2) (g:=fun p ↦ 2*(Y p.1*Y p.2))
    ((hi2.mul_prod hc).add (hc.mul_prod hi2)) ((hi.mul_prod hi).const_mul _),
    integral_add (hi2.mul_prod hc) (hc.mul_prod hi2), integral_const_mul (2:ℝ),
    integral_prod_mul v c,integral_prod_mul c v,integral_prod_mul Y Y,hm]
  simp [c,v,smul_eq_mul]; ring

/-- Squared internal differences in an arc agree with the central folded
lag moment as long as its full width is at most half a period. -/
theorem arc_internal_moment (μ : Measure ℝ) [IsFiniteMeasure μ] {L c s b : ℝ}
    (hs : 0 < s) (hL : 2*s ≤ L/2)
    (hmean : ∫ x in centeredArc L c s, centeredCoordinate L c x-b ∂μ = 0) :
    2*μ.real (centeredArc L c s)*
      (∫ x in centeredArc L c s, (centeredCoordinate L c x-b)^2 ∂μ) ≤
      ∫ p : ℝ×ℝ, lagMoment L (2*s) (p.2-p.1) ∂μ.prod μ := by
  let T := centeredCoordinate L c
  let B := centeredArc L c s
  let ν := μ.restrict B
  let Y (x : ℝ) := T x-b
  have hB := centeredArc_measurable L c s
  have H (x : ℝ) (hx : x ∈ B) : |Y x| ≤ s+|b| := (abs_sub _ _).trans (add_le_add (show |T x| ≤ s from hx) le_rfl)
  have hT := centeredCoordinate_measurable L c
  have hi : Integrable Y ν := (integrable_const (s+|b|)).mono' ((hT.sub measurable_const).aestronglyMeasurable)
    ((ae_restrict_mem hB).mono H)
  have h2 : Integrable (fun x ↦ (Y x)^2) ν := by
    refine (integrable_const ((s+|b|)^2)).mono' ((hT.sub measurable_const).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hB] with x hx
    simpa [Real.norm_eq_abs,abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (H x hx) 2
  have he := finite_pair_moment ν hi h2 hmean
  have mass : ν.real univ = μ.real B := by simp [ν,measureReal_def]
  rw [mass] at he
  change 2*μ.real B*(∫ x, (Y x)^2 ∂ν) ≤ _
  rw [← he]
  have hae : ∀ᵐ p ∂ν.prod ν, p.1 ∈ B ∧ p.2 ∈ B :=
    (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_restrict_mem hB)).and
      (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_restrict_mem hB))
  have eqn : (fun p : ℝ×ℝ ↦ (Y p.2-Y p.1)^2) =ᵐ[ν.prod ν] fun p ↦ lagMoment L (2*s) (p.2-p.1) := by
    filter_upwards [hae] with p hh
    have H := (abs_sub (T p.2) (T p.1)).trans
      (add_le_add (show |T p.2| ≤ s from hh.2) (show |T p.1| ≤ s from hh.1))
    have hg : |T p.2-T p.1| ≤ 2*s := by linarith
    have hpos : 0 < L := by linarith
    have hcoe : ((p.2-p.1:ℝ):AddCircle L) = ((T p.2-T p.1:ℝ):AddCircle L) := by
      simp only [AddCircle.coe_sub,T,centeredCoordinate_coe]; abel
    have hn := (AddCircle.norm_coe_eq_abs_iff (p:=L) (x:=T p.2-T p.1) hpos.ne').mpr (by rw [abs_of_pos hpos]; exact hg.trans hL)
    rw [lagMoment,hcoe,hn]
    simp only [hg,↓reduceIte,sq_abs,Y]
    ring
  rw [integral_congr_ae eqn]
  have hM : Integrable (fun p : ℝ×ℝ ↦ lagMoment L (2*s) (p.2-p.1)) (μ.prod μ) := by
    refine (integrable_const ((2*s)^2 : ℝ)).mono' ?_ (Filter.Eventually.of_forall (fun p ↦ ?_))
    · exact ((lagMoment_measurable L (2*s)).comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
    · obtain ⟨hl,hu⟩ := lagMoment_bounds (L:=L) (R:=2*s) (by linarith) (p.2-p.1)
      simpa only [Real.norm_eq_abs,abs_of_nonneg hl] using hu
  exact integral_mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
    (Filter.Eventually.of_forall fun p ↦ (lagMoment_bounds (L:=L) (R:=2*s) (by linarith) (p.2-p.1)).1) hM

end DiffBases
