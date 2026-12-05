import Polya.R1Soundness
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Polya.R1
open Set Filter Topology MeasureTheory

private abbrev Box := Icc (0:ℝ) 1 × Icc (-1:ℝ) 1 × Icc (0:ℝ) 1
private def eligible (r : ℝ) (s : Box) : Prop :=
  (s.2.1:ℝ)^2 ≤ (s.2.2:ℝ) ∧ (s.1:ℝ)*(r-(s.2.1:ℝ))^2 ≤
    (1-(s.1:ℝ))*((s.2.2:ℝ)-(s.2.1:ℝ)^2)
private def val (z : Trial) (r : ℝ) (s : Box) := score z r s.1 s.2.1 s.2.2

def radialMaximum (z : Trial) (r : ℝ) := sSup (val z r '' {s | eligible r s})

private theorem closed_eligible : IsClosed {rs : ℝ × Box | eligible rs.1 rs.2} := by
  have h1 := isClosed_le (f := fun z : ℝ × Box => (z.2.2.1:ℝ)^2) (g := fun z => (z.2.2.2:ℝ)) (by fun_prop) (by fun_prop)
  have h2 := isClosed_le (f := fun z : ℝ × Box => (z.2.1:ℝ)*(z.1-(z.2.2.1:ℝ))^2)
    (g := fun z => (1-(z.2.1:ℝ))*((z.2.2.2:ℝ)-(z.2.2.1:ℝ)^2)) (by fun_prop) (by fun_prop)
  exact h1.inter h2

private theorem witness_zero (r : ℝ) : ∃ s : Box, eligible r s ∧ (s.1:ℝ) = 0 := by
  refine ⟨(⟨0,by constructor <;> norm_num⟩,⟨0,by constructor <;> norm_num⟩,
    ⟨0,by constructor <;> norm_num⟩),?_,rfl⟩
  simp [eligible]

private theorem max_data (z : Trial) (r : ℝ) :
    ∃ s, eligible r s ∧ val z r s = radialMaximum z r ∧
      ∀ p, eligible r p → val z r p ≤ radialMaximum z r := by
  have hc : IsClosed {s | eligible r s} := closed_eligible.preimage (continuous_const.prodMk continuous_id)
  have hne : {s | eligible r s}.Nonempty := by obtain ⟨s,h,_⟩ := witness_zero r; exact ⟨s,h⟩
  have cv : Continuous (val z r) := by unfold val score objective; fun_prop
  have hi := hc.isCompact.image_of_continuousOn cv.continuousOn
  obtain ⟨s,hs,eq⟩ := hi.sSup_mem (hne.image _)
  exact ⟨s,hs,eq,fun p hp => le_csSup hi.bddAbove ⟨p,hp,rfl⟩⟩

theorem radialMaximum_usc (z : Trial) : UpperSemicontinuous (radialMaximum z) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro t
  let W := {rs : ℝ × Box | eligible rs.1 rs.2 ∧ t ≤ val z rs.1 rs.2}
  have cv : Continuous (fun rs : ℝ × Box => val z rs.1 rs.2) := by unfold val score objective; fun_prop
  have hw : IsClosed W := closed_eligible.inter (isClosed_le (continuous_const (y := t)) cv)
  have eq : radialMaximum z ⁻¹' Ici t = Prod.fst '' W := by
    ext r
    obtain ⟨s,hs,he,hu⟩ := max_data z r
    constructor
    · intro hr; exact ⟨(r,s),⟨hs,he.symm ▸ hr⟩,rfl⟩
    · rintro ⟨⟨r,s⟩,⟨hw,h'⟩,rfl⟩
      exact h'.trans ((max_data z r).choose_spec.2.2 s hw)
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ hw

theorem score_le_maximum (z : Trial) {r f p E : ℝ} (h : Occupation r f p E) :
    score z r f p E ≤ radialMaximum z r := by
  have h1 : p ∈ Icc (-1:ℝ) 1 := by constructor <;> nlinarith [h.energy,h.atMostUnitEnergy,sq_nonneg (p+1),sq_nonneg (p-1)]
  let s : Box := (⟨f,h.nonneg,h.atMostOne⟩,⟨p,h1⟩,⟨E,(sq_nonneg p).trans h.energy,h.atMostUnitEnergy⟩)
  exact (max_data z r).choose_spec.2.2 s ⟨h.energy,h.gram⟩

theorem maximum_profile (z : Trial) : Profile z (radialMaximum z) := by
  intro r _ u hu
  obtain ⟨s,hs,he,_⟩ := max_data z r
  exact he ▸ hu _ _ _ ⟨s.1.2.1,s.1.2.2,hs.1,s.2.2.2.2,hs.2⟩

private theorem max_nn (z : Trial) (r : ℝ) : 0 ≤ radialMaximum z r := by
  obtain ⟨s,hs,he⟩ := witness_zero r
  have h := (max_data z r).choose_spec.2.2 s hs
  simpa [val,score,he] using h

/-- Sharp radial supremum with the full polynomial certificate. -/
theorem maximum_integral {z : Trial} {R : ℚ} {t : ℕ} (hz : z.cutoffOK R = true)
    (hc : Cover z 0 R t) :
    IntegrableOn (radial z.n (radialMaximum z)) (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), radial z.n (radialMaximum z) r) ≤ (t:ℝ)/10^18 := by
  let G := fun r => if 0 ≤ r then radialMaximum z r else 0
  have hG : Profile z G := by intro r hr; simpa [G,hr] using maximum_profile z r hr
  have hmeas : Measurable G := Measurable.ite measurableSet_Ici (radialMaximum_usc z).measurable measurable_const
  have mz : Measurable (radial z.n G) := ((measurable_const.mul (measurable_id.pow_const _)).mul hmeas)
  have hzero (r : ℝ) (hr : r ∉ Icc (0:ℝ) (R:ℝ)) : radial z.n G r = 0 := by
    by_cases h : 0 ≤ r
    · have hR : (R:ℝ) ≤ r := le_of_lt (lt_of_not_ge (fun hh => hr ⟨h,hh⟩))
      have hh := le_antisymm (cutoff_nonpositive hz (maximum_profile z) r hR) (max_nn z r)
      simp [radial,G,h,hh]
    · simp [radial,G,h]
  have finite : Integrable (radial z.n G) := by
    have himg := (radialMaximum_usc z).upperSemicontinuousOn (Icc (0:ℝ) (R:ℝ))
    have hR : (0:ℝ) ≤ R := by
      have h := hz
      simp only [Trial.cutoffOK,Bool.and_eq_true_iff,decide_eq_true_eq] at h
      exact_mod_cast h.1.2.le
    obtain ⟨b,hb,hbmax⟩ := UpperSemicontinuousOn.exists_isMaxOn (show (Icc (0:ℝ) (R:ℝ)).Nonempty from ⟨0,le_rfl,hR⟩) isCompact_Icc himg
    have hi : IntegrableOn (radial z.n G) (Icc (0:ℝ) R) := by
      apply IntegrableOn.of_bound (C := (z.n:ℝ)*(R:ℝ)^(z.n-1)*radialMaximum z b) isCompact_Icc.measure_lt_top mz.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with r hr
      have hb : radialMaximum z r ≤ radialMaximum z b := hbmax hr
      rw [Real.norm_eq_abs,radial,show G r = _ from if_pos hr.1,abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.1 _)) (max_nn z r))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 _) (Nat.cast_nonneg _))
        hb (max_nn z r) (by positivity)
    apply (integrable_indicator_iff measurableSet_Icc).mpr hi |>.congr
    exact ae_of_all _ (fun x => by by_cases h : x ∈ Icc (0:ℝ) R <;> simp [h,hzero])
  have eq : (radial z.n G) =ᵐ[volume.restrict (Ioi (0:ℝ))] (radial z.n (radialMaximum z)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x (hx : 0<x)
    simp [radial,G,hx.le]
  exact ⟨finite.restrict.congr eq,(integral_congr_ae eq).symm ▸ full_integral hz hc hG finite⟩

end Polya.R1
