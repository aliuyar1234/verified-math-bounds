import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory

namespace DiffBases

noncomputable def window (r z : ℝ) : ℝ := max 0 (1 - z^2/r^2)

/-- A second convolution with the centered seed dominates a narrower parabolic
window. The width increase only depends on the second moment. -/
theorem centered_window_minorant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun x : ℝ ↦ x) μ) (hi₂ : Integrable (fun x : ℝ ↦ x^2) μ)
    (hmean : ∫ x, x ∂μ = 0) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ)
    (hsize : t^2 + (∫ x, x^2 ∂μ) ≤ ρ^2) (z : ℝ) :
    (t^2/ρ^2) * window t z ≤ ∫ x, window ρ (z-x) ∂μ := by
  let Q (x : ℝ) := 1-(z-x)^2/ρ^2
  have he (x : ℝ) : (z-x)^2 = z^2 - (2*z)*x + x^2 := by ring
  have hsq : Integrable (fun x : ℝ ↦ (z-x)^2) μ := by
    simp_rw [he]
    exact ((integrable_const _).sub (hi.const_mul _)).add hi₂
  have hQ : Integrable Q μ := (integrable_const _).sub (hsq.div_const _)
  have hW : Integrable (fun x ↦ window ρ (z-x)) μ :=
    (integrable_const (0 : ℝ)).sup hQ
  rw [window]
  rcases le_total (1-z^2/t^2) 0 with hz | hz
  · rw [max_eq_left hz,mul_zero]
    exact integral_nonneg (fun _ ↦ le_max_left _ _)
  · rw [max_eq_right hz]
    have hb : ∫ x, Q x ∂μ ≤ ∫ x, window ρ (z-x) ∂μ :=
      integral_mono hQ hW (fun _ ↦ le_max_right _ _)
    apply le_trans _ hb
    dsimp [Q]
    rw [integral_sub (integrable_const _) (hsq.div_const _),integral_div]
    simp_rw [he]
    have hlin : Integrable (fun x : ℝ ↦ z^2 - (2*z)*x) μ :=
      (integrable_const _).sub (hi.const_mul _)
    rw [integral_add hlin hi₂,integral_sub (integrable_const _) (hi.const_mul _),
      integral_const_mul,hmean]
    simp only [integral_const,probReal_univ,one_smul,mul_zero,sub_zero]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hsize)]

theorem window_seed_integral (μ : Measure ℝ) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    {S : Set ℝ} (hS : MeasurableSet S) (hin : Set.Ioo (-r) r ⊆ S) (hout : S ⊆ Set.Icc (-r) r) :
    (∫ x, window r (-x) ∂μ) = ∫ x in S, 1-x^2/r^2 ∂μ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
    (f := fun x ↦ window r (-x)) (by
      intro x hx
      have hn : x ∉ Set.Ioo (-r) r := fun hp ↦ hx (hin hp)
      simp only [Set.mem_Ioo,not_and_or,not_lt] at hn
      rw [window,max_eq_left]
      apply sub_nonpos.mpr
      apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
      rcases hn with h | h <;> nlinarith [sq_nonneg (x+r),sq_nonneg (x-r),
        mul_nonneg (show 0 ≤ 2*r by positivity) (show 0 ≤ |x|-r by grind [le_abs_self,neg_le_abs])] )]
  apply setIntegral_congr_fun hS
  intro x hx
  obtain ⟨hl,hu⟩ := hout hx
  change max 0 (1-(-x)^2/r^2) = 1-x^2/r^2
  rw [neg_sq,max_eq_right]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ r+x)]

theorem seed_peak_formula (μ : Measure ℝ) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    {S : Set ℝ} (hS : MeasurableSet S) (hin : Set.Ioo (-r) r ⊆ S) (hout : S ⊆ Set.Icc (-r) r) :
    (∫ x, window r (-x) ∂μ) = μ.real S - (∫ x in S, x^2 ∂μ)/r^2 := by
  rw [window_seed_integral μ hr hS hin hout,integral_sub (integrable_const _) ?_,
    integral_div,setIntegral_const,smul_eq_mul,mul_one]
  exact ((show Continuous (fun x : ℝ ↦ x^2/r^2) by fun_prop).integrableOn_Icc.mono_set hout)

/-- A maximum of the window potential centers its seed. Any measurable choice
of endpoints gives the same conclusion. -/
theorem maximum_window_barycenter (μ : Measure ℝ) [IsFiniteMeasure μ] {r : ℝ}
    (hr : 0 < r) {S : Set ℝ} (hS : MeasurableSet S) (hin : Set.Ioo (-r) r ⊆ S)
    (hout : S ⊆ Set.Icc (-r) r)
    (hmax : ∀ h : ℝ, (∫ x, window r (h-x) ∂μ) ≤ ∫ x, window r (-x) ∂μ) :
    ∫ x in S, x ∂μ = 0 := by
  let a := μ.real S
  let b := ∫ x in S, x ∂μ
  have ha : 0 ≤ a := measureReal_nonneg
  have hi : IntegrableOn (fun x : ℝ ↦ x) S μ :=
    continuous_id.integrableOn_Icc.mono_set hout
  have quad (h : ℝ) : IntegrableOn (fun x : ℝ ↦ 1-(h-x)^2/r^2) S μ :=
    (show Continuous (fun x : ℝ ↦ 1-(h-x)^2/r^2) by fun_prop).integrableOn_Icc.mono_set hout
  have full (h : ℝ) : Integrable (fun x : ℝ ↦ window r (h-x)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold window; fun_prop) ?_
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  have base := window_seed_integral μ hr hS hin hout
  have variation (h : ℝ) : 2*h*b ≤ h^2*a := by
    have hm := (setIntegral_le_integral (full h)
      (Filter.Eventually.of_forall (fun x ↦ le_max_left 0 (1-(h-x)^2/r^2))) (s:=S)).trans (hmax h)
    have hq := (integral_mono (quad h) (full h).integrableOn
      (fun x ↦ le_max_right 0 (1-(h-x)^2/r^2))).trans hm
    rw [base] at hq
    have e (x : ℝ) : 1-(h-x)^2/r^2 =
        (1-x^2/r^2) + ((2*h/r^2)*x - h^2/r^2) := by ring
    have hq0 : IntegrableOn (fun x : ℝ ↦ 1-x^2/r^2) S μ :=
      (show Continuous (fun x : ℝ ↦ 1-x^2/r^2) by fun_prop).integrableOn_Icc.mono_set hout
    simp_rw [e] at hq
    have hd : IntegrableOn (fun x : ℝ ↦ (2*h/r^2)*x - h^2/r^2) S μ :=
      (hi.const_mul _).sub (integrable_const _)
    rw [integral_add hq0 hd,integral_sub (hi.const_mul _) (integrable_const _),
      integral_const_mul,setIntegral_const,smul_eq_mul] at hq
    change 2*h*b ≤ h^2*μ.real S
    dsimp [b]
    have hs : (2*h/r^2)*(∫ x in S, x ∂μ) ≤ μ.real S*(h^2/r^2) := by linarith
    field_simp at hs
    linarith
  have h := variation (b/(a+1))
  have hp : 0 < a+1 := by linarith
  field_simp at h
  change b=0
  nlinarith [sq_nonneg b,mul_nonneg ha (sq_nonneg b)]

theorem maximum_window_boundary (μ : Measure ℝ) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    (hmax : ∀ h : ℝ, (∫ x, window r (h-x) ∂μ) ≤ ∫ x, window r (-x) ∂μ) :
    μ {-r} = 0 ∧ μ {r} = 0 := by
  let S := Set.Ioo (-r) r
  have hs : MeasurableSet S := measurableSet_Ioo
  have hsub : S ⊆ Set.Icc (-r) r := Set.Ioo_subset_Icc_self
  have hzero := maximum_window_barycenter μ hr hs (Set.Subset.rfl (s:=S)) hsub hmax
  have result (z : ℝ) (hz : z ≠ 0) (hn : z ∉ S) (hi : z ∈ Set.Icc (-r) r) : μ {z} = 0 := by
    have hu : insert z S ⊆ Set.Icc (-r) r := Set.insert_subset hi hsub
    have hz' := maximum_window_barycenter μ hr (hs.insert _) (Set.subset_insert _ _) hu hmax
    have hint : IntegrableOn (fun x : ℝ ↦ x) (Set.Icc (-r) r) μ := continuous_id.integrableOn_Icc
    have hd : Disjoint ({z}:Set ℝ) S := Set.disjoint_singleton_left.mpr hn
    rw [Set.insert_eq,setIntegral_union hd hs (hint.mono_set (Set.singleton_subset_iff.mpr hi))
      (hint.mono_set hsub),integral_singleton,hzero,add_zero,smul_eq_mul] at hz'
    exact (measureReal_eq_zero_iff (μ:=μ) (s:={z})).mp ((mul_eq_zero.mp hz').resolve_right hz)
  constructor
  · exact result (-r) (neg_ne_zero.mpr hr.ne') (by simp [S]) ⟨le_rfl,by linarith⟩
  · exact result r hr.ne' (by simp [S]) ⟨by linarith,le_rfl⟩

end DiffBases
