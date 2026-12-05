import DiffBases.Window
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Group.AddCircle

namespace DiffBases

open MeasureTheory Set Real

noncomputable def circleWindow (L r : ℝ) (c : AddCircle L) (x : ℝ) :=
  window r ‖c-(x : AddCircle L)‖

theorem circle_peak {L : ℝ} (hL : 0 < L) (r : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ c : AddCircle L, ∀ b : AddCircle L, (∫ x, circleWindow L r b x ∂μ) ≤
      ∫ x, circleWindow L r c x ∂μ := by
  let : Fact (0 < L) := ⟨hL⟩
  have hc : Continuous (fun c ↦ ∫ x, circleWindow L r c x ∂μ) := by
    refine continuous_of_dominated (bound:=fun _ ↦ (1:ℝ)) ?_ ?_ (integrable_const _) ?_
    · intro c
      apply Continuous.aestronglyMeasurable
      unfold circleWindow window
      fun_prop
    · intro c
      filter_upwards with x
      rw [circleWindow,window,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (sub_le_self _ (by positivity))
    · filter_upwards with x
      unfold circleWindow window
      fun_prop
  obtain ⟨c,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  exact ⟨c,fun b ↦ hm (Set.mem_univ b)⟩

private theorem circleWindow_bound (L r h x : ℝ) :
    window r (h-x) ≤ circleWindow L r (h:AddCircle L) x := by
  have he : ‖((h-x : ℝ):AddCircle L)‖ ≤ |h-x| := QuotientAddGroup.norm_mk_le_norm
  have he' : ‖((h-x : ℝ):AddCircle L)‖^2 ≤ (h-x)^2 := by
    nlinarith [sq_abs (h-x), mul_self_le_mul_self (norm_nonneg _) he]
  unfold circleWindow window
  apply max_le_max_left
  apply sub_le_sub_left
  change ‖((h-x : ℝ):AddCircle L)‖^2/r^2 ≤ _
  exact div_le_div_of_nonneg_right he' (sq_nonneg _)

/-- For a centered lift of the projected measure, a circular maximum is also
an ordinary maximum. Thus its seed has barycenter zero for any choice of endpoints. -/
theorem circle_peak_barycenter (μ : Measure ℝ) [IsFiniteMeasure μ] {L r : ℝ} (hL : 0 < L)
    (hr : 0 < r) (hlift : ∀ᵐ x ∂μ, |x| ≤ L/2) {S : Set ℝ} (hS : MeasurableSet S)
    (hin : Ioo (-r) r ⊆ S) (hout : S ⊆ Icc (-r) r)
    (hmax : ∀ c : AddCircle L, (∫ x, circleWindow L r c x ∂μ) ≤ ∫ x, circleWindow L r 0 x ∂μ) :
    ∫ x in S, x ∂μ = 0 := by
  apply maximum_window_barycenter μ hr hS hin hout
  intro h
  have intW {g : ℝ → ℝ} (hg : Continuous g) :
      Integrable (fun x ↦ window r (g x)) μ := by
    apply (integrable_const (1:ℝ)).mono' (by dsimp [window]; fun_prop)
    filter_upwards with x
    rw [window,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  calc (∫ x, window r (h-x) ∂μ) ≤ ∫ x, circleWindow L r (h:AddCircle L) x ∂μ :=
         integral_mono (intW (by fun_prop)) (intW (by fun_prop)) (circleWindow_bound L r h)
       _ ≤ _ := hmax _
       _ = _ := by
         apply integral_congr_ae
         filter_upwards [hlift] with x hx
         have normeq := (AddCircle.norm_coe_eq_abs_iff (p:=L) (x:=x) hL.ne').mpr
           (by simpa [abs_of_pos hL] using hx)
         simp [circleWindow,window,normeq]

noncomputable def centeredCoordinate (L c x : ℝ) : ℝ :=
  (x-c) - (round (L⁻¹*(x-c)) : ℤ)*L

theorem centeredCoordinate_measurable (L c : ℝ) : Measurable (centeredCoordinate L c) := by
  unfold centeredCoordinate
  simp only [round_eq]
  fun_prop

theorem centeredCoordinate_coe (L c x : ℝ) :
    ((centeredCoordinate L c x : ℝ) : AddCircle L) = (x : AddCircle L)-(c : AddCircle L) := by
  unfold centeredCoordinate
  rw [← zsmul_eq_mul,AddCircle.coe_sub,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero,sub_zero]
  rfl

theorem centeredCoordinate_abs {L : ℝ} (hL : 0 < L) (c x : ℝ) :
    |centeredCoordinate L c x| ≤ L/2 := by
  rw [centeredCoordinate,← AddCircle.norm_eq (p:=L) (x:=x-c)]
  simpa [abs_of_pos hL] using (AddCircle.norm_le_half_period L (x:=((x-c:ℝ):AddCircle L)) hL.ne')

/-- Choose and lift a maximum of the projected potential for any finite line
measure. The first moment of every permitted seed at this maximum vanishes. -/
theorem exists_centered_seed (μ : Measure ℝ) [IsFiniteMeasure μ] {L r : ℝ} (hL : 0 < L)
    (hr : 0 < r) : ∃ c : ℝ, ∀ S : Set ℝ, MeasurableSet S → Ioo (-r) r ⊆ S → S ⊆ Icc (-r) r →
      ∫ x in S, x ∂μ.map (centeredCoordinate L c) = 0 := by
  obtain ⟨b,hmax⟩ := circle_peak hL r μ
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective b
  let k := centeredCoordinate L c
  have hk := centeredCoordinate_measurable L c
  have hv : ∀ᵐ y ∂μ.map k, |y| ≤ L/2 :=
    (ae_map_iff hk.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
      (Filter.Eventually.of_forall (centeredCoordinate_abs hL c))
  have shift (h : AddCircle L) : (∫ y, circleWindow L r h y ∂μ.map k) =
      ∫ x, circleWindow L r (h+(c : AddCircle L)) x ∂μ := by
    rw [integral_map hk.aemeasurable (by unfold circleWindow window; fun_prop)]
    apply integral_congr_ae
    filter_upwards with x
    unfold circleWindow
    rw [centeredCoordinate_coe]
    congr 2
    abel
  refine ⟨c,fun S hS hin hout ↦ circle_peak_barycenter (μ.map k) hL hr hv hS hin hout ?_⟩
  intro h
  rw [shift,shift,zero_add]
  exact hmax _

private theorem window_integrable_of_continuous {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (r : ℝ) {g : α → ℝ} (hg : Continuous g) : Integrable (fun x ↦ window r (g x)) μ := by
  refine (integrable_const (1:ℝ)).mono' (Continuous.aestronglyMeasurable ?_) ?_
  · unfold window; fun_prop
  · filter_upwards with x
    rw [window,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))

theorem circle_reflected_convolution {L t ρ a : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (ha : 0 ≤ a)
    (μ σ : Measure ℝ) [IsFiniteMeasure μ] [IsProbabilityMeasure σ]
    (hsub : ENNReal.ofReal a • σ ≤ μ) (hi : Integrable (fun x : ℝ ↦ x) σ)
    (hi₂ : Integrable (fun x : ℝ ↦ x^2) σ) (hmean : ∫ x, x ∂σ = 0)
    (hsize : t^2 + (∫ x, x^2 ∂σ) ≤ ρ^2) (c : AddCircle L) :
    (a*(t^2/ρ^2)) * (∫ x, circleWindow L t c x ∂μ) ≤
      ∫ x, ∫ y, circleWindow L ρ c (x-y) ∂μ ∂μ := by
  have one (x : ℝ) :
      a*(t^2/ρ^2)*circleWindow L t c x ≤ ∫ y, circleWindow L ρ c (x-y) ∂μ := by
    obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (c-(x:AddCircle L))
    let z := centeredCoordinate L 0 v
    have hz : (z:AddCircle L) = c-(x:AddCircle L) := by
      simpa [z,centeredCoordinate_coe] using hv
    have hzabs : |z| = ‖c-(x:AddCircle L)‖ := by
      rw [← hv,AddCircle.norm_eq]; simp [z,centeredCoordinate]
    have hseed := centered_window_minorant σ hi hi₂ hmean ht hρ hsize (-z)
    have hwt : window t (-z) = circleWindow L t c x := by simp [circleWindow,← hzabs,window]
    rw [hwt] at hseed
    have hW (y : ℝ) : window ρ (-z-y) ≤ circleWindow L ρ c (x-y) := by
      have hh := circleWindow_bound L ρ (-z) y
      apply hh.trans_eq
      unfold circleWindow
      rw [AddCircle.coe_neg, hz, AddCircle.coe_sub]
      rw [show -(c-↑x)-(y:AddCircle L) = -(c-(↑x-↑y)) by abel,norm_neg]
    have hint (ν : Measure ℝ) [IsFiniteMeasure ν] :
        Integrable (fun y : ℝ ↦ circleWindow L ρ c (x-y)) ν :=
      window_integrable_of_continuous ν _ (by fun_prop)
    have hcomp := integral_mono (window_integrable_of_continuous σ _ (by fun_prop)) (hint σ) hW
    have hdom := integral_mono_measure hsub
      (Filter.Eventually.of_forall (fun y ↦ show 0 ≤ circleWindow L ρ c (x-y) from le_max_left _ _))
      (hint μ)
    rw [integral_smul_measure, ENNReal.toReal_ofReal ha, smul_eq_mul] at hdom
    exact (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (hseed.trans hcomp) ha).trans hdom)
  rw [← integral_const_mul]
  have hK : Integrable (fun p : ℝ × ℝ ↦ circleWindow L ρ c (p.1-p.2)) (μ.prod μ) :=
    window_integrable_of_continuous _ _ (by fun_prop)
  exact integral_mono ((window_integrable_of_continuous μ _ (by fun_prop)).const_mul _) hK.integral_prod_left one

end DiffBases

