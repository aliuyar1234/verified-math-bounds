import Polya.RadialSlope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp

noncomputable section
namespace Polya
open Set Filter Topology MeasureTheory

def regularInterval (L : ℝ) := Ioo (0:ℝ) L \ {1}
private abbrev K := Icc (-1:ℝ) 1

private theorem denominator {r p : ℝ} (hr : 0 < r) (h1 : r ≠ 1) (hp : p ∈ K) :
    0 < 1+r^2-2*r*p := by
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hp.2),sq_pos_of_ne_zero (sub_ne_zero.mpr h1)]

theorem continuousOn_radialValue (a b t L : ℝ) :
    ContinuousOn (fun r => radialValue a b r t) (regularInterval L) := by
  let R := regularInterval L
  let V := fun (r : R) (p : K) => oldScore a b r p + t*perturbSlope r p
  have hc : Continuous ↿V := by
    let x := fun z : R × K => (z.1:ℝ)
    let y := fun z : R × K => (z.2:ℝ)
    have cx : Continuous x := continuous_subtype_val.comp continuous_fst
    have cy : Continuous y := continuous_subtype_val.comp continuous_snd
    have cS : Continuous (fun z => occupationOne (x z) (y z)) := by
      apply (continuous_const.sub (cy.pow _)).div
        ((continuous_const.add (cx.pow _)).sub ((continuous_const.mul cx).mul cy))
      intro z
      exact (denominator z.1.2.1.1 z.1.2.2 z.2.2).ne'
    exact (cS.mul ((continuous_const.sub (cx.pow _)).sub (continuous_const.mul (cy.pow _)))).add
      (continuous_const.mul ((cS.mul cy).mul (cy.sub cx)))
  have hz := (isCompact_univ : IsCompact (univ : Set K)).continuous_sSup hc
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hz using 1
  funext r
  apply congrArg sSup
  ext w
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp⟩,mem_univ _,rfl⟩
  · rintro ⟨p,_,rfl⟩
    exact ⟨p,p.2,rfl⟩

theorem envelope_attains (a b r t : ℝ) (hr : 0 < r) (hr1 : r ≠ 1) :
    ∃ p ∈ K, radialValue a b r t = oldScore a b r p+t*perturbSlope r p ∧
      ∀ q ∈ K, oldScore a b r q+t*perturbSlope r q ≤ radialValue a b r t := by
  have hc : ContinuousOn (occupationOne r) K :=
    (continuousOn_const.sub (continuousOn_id.pow _)).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun x hx => (denominator hr hr1 hx).ne'
  let F := fun p => oldScore a b r p+t*perturbSlope r p
  have hF : ContinuousOn F K := (hc.mul (continuousOn_const.sub
    (continuousOn_const.mul (continuousOn_id.pow _)))).add
      (continuousOn_const.mul ((hc.mul continuousOn_id).mul (continuousOn_id.sub continuousOn_const)))
  have hk : IsCompact K := isCompact_Icc
  have hne : K.Nonempty := ⟨0,by constructor <;> norm_num⟩
  obtain ⟨p,hp,hm⟩ := hk.exists_isMaxOn hne hF
  have he : radialValue a b r t = F p :=
    le_antisymm (csSup_le (hne.image _) (fun _ ⟨q,hq,e⟩ => e ▸ hm hq))
      (le_csSup (hk.bddAbove_image hF) ⟨p,hp,rfl⟩)
  exact ⟨p,hp,he,fun q hq => he ▸ hm hq⟩

theorem abs_perturbSlope {r p : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (hp : p ∈ K) :
    |perturbSlope r p| ≤ 1+r := by
  have hN : 0 ≤ 1-p^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (by linarith [hp.1] : 0 ≤ p+1)]
  have hs : 0 ≤ occupationOne r p := div_nonneg hN (denominator hr hr1 hp).le
  have hs1 : occupationOne r p ≤ 1 := (div_le_one (denominator hr hr1 hp)).mpr (by nlinarith [sq_nonneg (r-p)])
  have hP : |p| ≤ 1 := abs_le.mpr hp
  have hsub : |p-r| ≤ 1+r := by
    have h := abs_sub p r
    rw [abs_of_pos hr] at h; linarith
  unfold perturbSlope
  rw [abs_mul,abs_mul,abs_of_nonneg hs]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hs1 hP (abs_nonneg _) zero_le_one) (abs_nonneg _))
  simpa using hsub

theorem radial_lipschitz (a b : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (s t : ℝ) :
    |radialValue a b r t-radialValue a b r s| ≤ |t-s| *(1+r) := by
  have upper (u v : ℝ) : radialValue a b r u-radialValue a b r v ≤ |u-v| *(1+r) := by
    obtain ⟨p,hp,hu,_⟩ := envelope_attains a b r u hr hr1
    obtain ⟨_,_,_,hv⟩ := envelope_attains a b r v hr hr1
    have h : (u-v)*perturbSlope r p ≤ |u-v| *(1+r) := (le_abs_self ((u-v)*perturbSlope r p)).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_perturbSlope hr hr1 hp) (abs_nonneg _))
    linarith [hv p hp]
  exact abs_le.mpr ⟨by have h := upper s t; rw [abs_sub_comm s t] at h; linarith, upper t s⟩

def truncatedJ (n : ℕ) (a b L t : ℝ) := ∫ r in regularInterval L,
  (n:ℝ)*r^(n-1)*radialValue a b r t

/-- The right derivative of the integrated perturbation at the unperturbed
trial is strictly negative. The interval may be any common support interval
whose upper endpoint exceeds one. -/
theorem integral_right_derivative_neg {n : ℕ} (hn : 0 < n) {a b L : ℝ} (ha : 1 < a)
    (hb : 0 < b) (hL : 1 < L) :
    ∃ d < 0, HasDerivWithinAt (truncatedJ n a b L) d (Ioi 0) 0 := by
  let D := regularInterval L
  let μ : Measure ℝ := volume.restrict D
  have md : MeasurableSet D := measurableSet_Ioo.diff (measurableSet_singleton _)
  have aeD : ∀ᵐ r ∂μ, r ∈ D := ae_restrict_mem md
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono (show D ⊆ Ioo 0 L from diff_subset)))
  let w := fun r : ℝ => (n:ℝ)*r^(n-1)
  let W := (n:ℝ)*L^(n-1)
  let B := W*(1+L)
  let F := fun t r => w r*radialValue a b r t
  let Q := fun t r => (F t r-F 0 r)/t
  let d := fun r => w r * derivWithin (radialValue a b r) (Ioi 0) 0
  have cw : Continuous w := by unfold w; fun_prop
  have meas (t) : AEStronglyMeasurable (F t) μ :=
    (cw.continuousOn.mul (continuousOn_radialValue a b t L)).aestronglyMeasurable md
  have mq (t) : AEStronglyMeasurable (Q t) μ := by
    simpa only [Q,div_eq_mul_inv,Pi.sub_apply] using ((meas t).sub (meas 0)).mul_const (t⁻¹)
  have wh {r : ℝ} (hr : r ∈ D) : 0 < w r ∧ w r ≤ W :=
    ⟨mul_pos (by exact_mod_cast hn) (pow_pos hr.1.1 _),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.1.le hr.1.2.le _) (Nat.cast_nonneg _)⟩
  have bound (t : ℝ) (r) (hr : r ∈ D) : ‖Q t r‖ ≤ B := by
    by_cases ht : t = 0
    · simp [Q,ht,B,W, show 0 ≤ L by linarith]
      positivity
    · have h := radial_lipschitz a b hr.1.1 hr.2 0 t
      simp only [sub_zero] at h
      rw [show Q t r = w r*((radialValue a b r t-radialValue a b r 0)/t) by
        dsimp [Q,F]; ring,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (wh hr).1]
      apply mul_le_mul (wh hr).2 _ (by positivity) ((wh hr).1.le.trans (wh hr).2)
      apply (div_le_iff₀ (abs_pos.mpr ht)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hr.1.2.le (abs_nonneg t)]
  have qlim {r : ℝ} (hr : r ∈ D) :
      Tendsto (fun t => Q t r) (𝓝[>] 0) (𝓝 (d r)) ∧
        (r^2 < a → d r < 0) ∧ (a ≤ r^2 → d r = 0) := by
    obtain ⟨u,hu,neg,zero⟩ := active_derivative hr.1.1 hr.2 hb (a := a)
    have hder := hu.derivWithin (uniqueDiffWithinAt_Ioi 0)
    have hh := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp (hu.const_mul (w r))
    simp only [slope_fun_def_field,sub_zero] at hh
    dsimp only [d]; rw [hder]
    exact ⟨hh,fun h => mul_neg_of_pos_of_neg (wh hr).1 (neg h),fun h => by rw [zero h,mul_zero]⟩
  have lim : ∀ᵐ r ∂μ, Tendsto (fun t => Q t r) (𝓝[>] 0) (𝓝 (d r)) := aeD.mono fun _ hr => (qlim hr).1
  have bd (t) : ∀ᵐ r ∂μ, ‖Q t r‖ ≤ B := aeD.mono (bound t)
  have iB : Integrable (fun _ : ℝ => B) μ := integrable_const B
  have ider : Integrable d μ := iB.mono' (aestronglyMeasurable_of_tendsto_ae _ mq lim)
    (aeD.mono fun r hr => le_of_tendsto ((qlim hr).1.norm) (Eventually.of_forall fun t => bound t r hr))
  have negAe : ∀ᵐ r ∂μ, 0 ≤ -d r := aeD.mono fun r hr => by
    rcases lt_or_ge (r^2) a with h | h
    · linarith [(qlim hr).2.1 h]
    · rw [(qlim hr).2.2 h]; simp
  have sub : Ioo (0:ℝ) 1 ⊆ Function.support (fun r => -d r) := by
    intro r hr
    have hrD : r ∈ D := ⟨⟨hr.1,hr.2.trans hL⟩,hr.2.ne⟩
    exact neg_ne_zero.mpr ((qlim hrD).2.1 (by nlinarith [mul_pos hr.1 (sub_pos.mpr hr.2)])).ne
  have pos : 0 < μ (Ioo (0:ℝ) 1) := by
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr
      (show Ioo (0:ℝ) 1 ⊆ D from fun _ hr => ⟨⟨hr.1,hr.2.trans hL⟩,hr.2.ne⟩),Real.volume_Ioo]
    norm_num
  have ineg := (integral_pos_iff_support_of_nonneg_ae negAe ider.neg).mpr (pos.trans_le (measure_mono sub))
  rw [integral_neg] at ineg
  refine ⟨∫ r, d r ∂μ,by linarith,?_⟩
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall mq) (Eventually.of_forall bd) iB lim
  have i0 : Integrable (F 0) μ := by
    apply (integrable_const (W*a)).mono' (meas 0)
    filter_upwards [aeD] with r hr
    obtain ⟨p,hp,hv,hmax⟩ := envelope_attains a b r 0 hr.1.1 hr.2
    have v0 : 0 ≤ radialValue a b r 0 := by
      simpa [oldScore,occupationOne] using hmax 1 (by constructor <;> norm_num)
    have vs : 0 ≤ occupationOne r p := by
      apply div_nonneg _ (denominator hr.1.1 hr.2 hp).le
      nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (by linarith [hp.1] : 0 ≤ p+1)]
    have vs1 : occupationOne r p ≤ 1 := (div_le_one (denominator hr.1.1 hr.2 hp)).mpr (by nlinarith [sq_nonneg (r-p)])
    have va : radialValue a b r 0 ≤ a := by
      simp only [hv,zero_mul,add_zero,oldScore]
      apply le_trans (b := occupationOne r p*a) (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hb.le (sq_nonneg p),sq_nonneg r]) vs)
      simpa using mul_le_mul_of_nonneg_right vs1 (by linarith : 0 ≤ a)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (wh hr).1.le v0)]
    exact mul_le_mul (wh hr).2 va v0 ((wh hr).1.le.trans (wh hr).2)
  apply (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mpr
  apply hlim.congr' _
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have it : Integrable (F t) μ := by
    have hh := ((iB.mono' (mq t) (bd t)).const_mul t).add i0
    apply hh.congr
    exact ae_of_all _ fun r => by dsimp [Q]; field_simp [ht.ne']; ring
  rw [slope_def_field,sub_zero]
  dsimp only [Q,truncatedJ]
  rw [integral_div,integral_sub it i0]

end Polya
