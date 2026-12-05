import Polya.November
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Polya
open Set Filter Topology MeasureTheory

private theorem occ_bounds {r p : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (hp : p ∈ Icc (-1:ℝ) 1) :
    0 ≤ occupationOne r p ∧ occupationOne r p ≤ 1 := by
  have H : 0 < 1+r^2-2*r*p := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hr1),mul_nonneg hr.le (sub_nonneg.mpr hp.2)]
  refine ⟨div_nonneg ?_ H.le,(div_le_one H).mpr (by nlinarith [sq_nonneg (r-p)])⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (by linarith [hp.1] : 0 ≤ p+1)]

theorem old_bounds {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (hr1 : r ≠ 1) : 0 ≤ radialValue a b r 0 ∧ radialValue a b r 0 ≤ a ∧
      (a-r^2)/(1+r^2) ≤ radialValue a b r 0 := by
  obtain ⟨p,hp,he,hm⟩ := envelope_attains a b r 0 hr hr1
  obtain ⟨h0,h1⟩ := occ_bounds hr hr1 hp
  refine ⟨by simpa [oldScore,occupationOne] using hm 1 (by constructor <;> norm_num),?_,?_⟩
  · rw [he,zero_mul,add_zero]
    unfold oldScore
    calc
      _ ≤ occupationOne r p*a := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hb (sq_nonneg p),sq_nonneg r]) h0
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right h1 ha
  · simpa [oldScore,occupationOne,div_eq_mul_inv,mul_comm] using hm 0 (by constructor <;> norm_num)

private theorem param_lip (a c b : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    |radialValue a b r 0-radialValue c b r 0| ≤ |a-c| := by
  have up (u v : ℝ) : radialValue u b r 0-radialValue v b r 0 ≤ |u-v| := by
    obtain ⟨p,hp,he,_⟩ := envelope_attains u b r 0 hr hr1
    obtain ⟨_,_,_,hm⟩ := envelope_attains v b r 0 hr hr1
    have h := hm p hp
    obtain ⟨s0,s1⟩ := occ_bounds hr hr1 hp
    have hh := mul_le_mul_of_nonneg_left (le_abs_self (u-v)) s0
    have hh' := mul_le_mul_of_nonneg_right s1 (abs_nonneg (u-v))
    simp only [zero_mul,add_zero,oldScore] at h he
    linarith
  exact abs_le.mpr ⟨by have h := up c a; rw [abs_sub_comm c a] at h; linarith,up a c⟩

private def density (n : ℕ) (a b r : ℝ) := (n:ℝ)*r^(n-1)*radialValue a b r 0

private theorem integ_old {n : ℕ} {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    IntegrableOn (density n a b) (regularInterval L) := by
  let D := regularInterval L
  let μ : Measure ℝ := volume.restrict D
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono (show D ⊆ Ioo 0 L from diff_subset)))
  have meas : MeasurableSet D := measurableSet_Ioo.diff (measurableSet_singleton _)
  have hc : ContinuousOn (density n a b) D := (continuousOn_const.mul (continuousOn_id.pow _)).mul (continuousOn_radialValue a b 0 L)
  apply (integrable_const (μ := μ) ((n:ℝ)*L^(n-1)*a)).mono' (hc.aestronglyMeasurable meas)
  filter_upwards [ae_restrict_mem (μ := volume) meas] with r hr
  have h := old_bounds ha hb hr.1.1 hr.2
  rw [Real.norm_eq_abs,density,abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.1.1.le _)) h.1)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.1.le hr.1.2.le _) (Nat.cast_nonneg _))
    h.2.1 h.1 (by positivity)

theorem novemberJ_continuousOn (n : ℕ) {b A : ℝ} (hb : 0 ≤ b) (hA : 1 ≤ A) :
    ContinuousOn (fun a => novemberJ n a b 0) (Icc 1 A) := by
  let L := A+4
  let D := regularInterval L
  let μ : Measure ℝ := volume.restrict D
  have hl : 0 ≤ L := by dsimp [L]; linarith
  have md : MeasurableSet D := measurableSet_Ioo.diff (measurableSet_singleton _)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono (show D ⊆ Ioo 0 L from diff_subset)))
  let C := (n:ℝ)*L^(n-1)*μ.real univ
  have lip {a c : ℝ} (ha : a ∈ Icc 1 A) (hc : c ∈ Icc 1 A) :
      dist (novemberJ n a b 0) (novemberJ n c b 0) ≤ C*dist a c := by
    have eq (z : ℝ) (hz : z ∈ Icc 1 A) : novemberJ n z b 0 = ∫ r, density n z b r ∂μ :=
      novemberJ_eq_truncated hz.1 hb (by norm_num) (by dsimp [L]; linarith [hz.2])
    rw [eq a ha,eq c hc,Real.dist_eq,← integral_sub (integ_old (by linarith [ha.1]) hb hl)
      (integ_old (by linarith [hc.1]) hb hl)]
    have bd : ∀ᵐ r ∂μ, ‖density n a b r-density n c b r‖ ≤ (n:ℝ)*L^(n-1)*dist a c := by
      filter_upwards [ae_restrict_mem (μ := volume) md] with r hr
      have hh := param_lip a c b hr.1.1 hr.2
      simp only [density, ← mul_sub,Real.norm_eq_abs,abs_mul,Real.dist_eq]
      rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (pow_nonneg hr.1.1.le _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.1.le hr.1.2.le _) (Nat.cast_nonneg _)) hh
        (abs_nonneg _) (by positivity)
    have h := norm_integral_le_of_norm_le_const bd
    simpa [C,Real.norm_eq_abs,mul_assoc,mul_left_comm,mul_comm] using h
  have cpos : 0 ≤ C := by dsimp [C]; positivity
  exact (LipschitzOnWith.of_dist_le_mul (K := ⟨C,cpos⟩) (fun _ hx _ hy => lip hx hy)).continuousOn

theorem J_positive {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) :
    0 < novemberJ n a b 0 := by
  let L := a+4
  let D := regularInterval L
  let μ : Measure ℝ := volume.restrict D
  have md : MeasurableSet D := measurableSet_Ioo.diff (measurableSet_singleton _)
  have incl : Ioo (0:ℝ) 1 ⊆ D := fun x hx => ⟨⟨hx.1,by dsimp [L]; linarith [hx.2]⟩,hx.2.ne⟩
  rw [novemberJ_eq_truncated ha hb (by norm_num) (le_rfl : a+4 ≤ L)]
  change 0 < ∫ r, density n a b r ∂μ
  apply (integral_pos_iff_support_of_nonneg_ae (ae_restrict_mem md |>.mono fun r hr =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.1.1.le _)) (old_bounds (by linarith : 0 ≤ a) hb hr.1.1 hr.2).1)
    (integ_old (by linarith : 0 ≤ a) hb (by dsimp [L]; linarith : 0 ≤ L))).mpr
  have pos : 0 < μ (Ioo 0 1) := by
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr incl,Real.volume_Ioo]; norm_num
  apply pos.trans_le (measure_mono ?_)
  intro r hr
  have h := (old_bounds (by linarith : 0 ≤ a) hb hr.1 hr.2.ne).2.2
  exact (mul_pos (mul_pos (by exact_mod_cast hn) (pow_pos hr.1 _))
    (lt_of_lt_of_le (div_pos (by nlinarith [mul_pos hr.1 (sub_pos.mpr hr.2)]) (by positivity)) h)).ne'

/-- The logarithmic test on [1,R] controls trials with arbitrarily large a
uniformly in every dimension n ≥ 2. -/
theorem novemberJ_log_lower {n : ℕ} (hn : 2 ≤ n) {a b R : ℝ} (hR : 1 < R)
    (hb : 0 ≤ b) (ha : 2*R^2 ≤ a) :
    (a/2)*Real.log R ≤ novemberJ n a b 0 := by
  have hr2 : 1 < R^2 := by nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) hR]
  have ha1 : 1 ≤ a := by linarith
  let L := a+4
  let D := regularInterval L
  have hLR : R < L := by dsimp [L]; nlinarith [sq_nonneg (R-1)]
  have incl : Ioo (1:ℝ) R ⊆ D := fun x hx =>
    ⟨⟨by linarith [hx.1],hx.2.trans hLR⟩,Ne.symm hx.1.ne⟩
  have md : MeasurableSet D := measurableSet_Ioo.diff (measurableSet_singleton _)
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hsub := setIntegral_mono_set (f := density n a b) (integ_old (n := n) (by linarith : 0 ≤ a) hb hL)
    ((ae_restrict_mem (μ := volume) md).mono (fun r hr =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.1.1.le _)) (old_bounds (by linarith : 0 ≤ a) hb hr.1.1 hr.2).1))
    incl.eventuallySubset
  rw [novemberJ_eq_truncated ha1 hb (by norm_num) (le_rfl : a+4 ≤ L)]
  apply le_trans _ hsub
  have invI : IntervalIntegrable (fun r : ℝ => r⁻¹) volume 1 R :=
    (continuousOn_inv₀.mono (by intro x hx; rw [uIcc_of_le hR.le] at hx; exact ne_of_gt (by linarith [hx.1]))).intervalIntegrable
  have hsmall : (∫ r in Ioo (1:ℝ) R, a/2*r⁻¹) = a/2*Real.log R := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_const_mul,integral_inv_of_pos (by norm_num) (by linarith)]
    simp
  rw [← hsmall]
  apply setIntegral_mono_on (invI.const_mul _ |>.1.mono_set Ioo_subset_Ioc_self) ((integ_old (by linarith : 0 ≤ a) hb hL).mono_set incl) measurableSet_Ioo
  intro r hr
  have hr0 : 0 < r := by linarith [hr.1]
  have rp : r^2 ≤ r^n := pow_le_pow_right₀ hr.1.le hn
  have nr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1+r^2 ≤ (n:ℝ)*r^n := by nlinarith [mul_nonneg (sub_nonneg.mpr nr) (pow_nonneg hr0.le n),mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hr.1.le]
  have h2 : a/2 ≤ a-r^2 := by nlinarith [pow_le_pow_left₀ hr0.le hr.2.le 2]
  have he := (old_bounds (by linarith : 0 ≤ a) hb hr0 (Ne.symm hr.1.ne)).2.2
  unfold density
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ hr0]
  have hpow : r^(n-1)*r = r^n := by rw [←pow_succ]; congr 1; omega
  calc
    _ ≤ (a-r^2)*((n:ℝ)*r^n) := mul_le_mul h2 h1 (by positivity) (by linarith)
    _ = _ := by rw [← hpow]; ring

/-- Attainment of the November variational quotient on its open trial range. -/
theorem attained_november {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    ∃ a : ℝ, 1 < a ∧ ∀ x : ℝ, 1 < x →
      (x-1)/novemberJ n x b 0 ≤ (a-1)/novemberJ n a b 0 := by
  let Q := fun x : ℝ => (x-1)/novemberJ n x b 0
  have h2 : 0 < Q 2 := div_pos (by norm_num) (J_positive (by omega) (by norm_num) hb)
  let R := Real.exp (4/Q 2)
  have hR : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
  let A := 2*R^2
  have hA : 2 ≤ A := by dsimp [A]; nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hR.le]
  have upper {x} (hx : A ≤ x) : Q x ≤ Q 2 := by
    have hh := novemberJ_log_lower hn hR hb hx
    dsimp only [R] at hh
    rw [Real.log_exp] at hh
    apply (div_le_iff₀ (J_positive (by omega) (by linarith) hb)).mpr
    have h := mul_le_mul_of_nonneg_right hh h2.le
    have he : x/2*(4/Q 2)*Q 2 = 2*x := by field_simp; ring
    rw [he] at h; linarith
  have hc : ContinuousOn Q (Icc 1 A) := (continuousOn_id.sub continuousOn_const).div
    (novemberJ_continuousOn n hb (by linarith)) (fun x hx => (J_positive (by omega) hx.1 hb).ne')
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨2,by constructor <;> linarith⟩ hc
  have hx2 : Q 2 ≤ Q x := hm (show (2:ℝ) ∈ Icc 1 A from ⟨by norm_num,hA⟩)
  have x1 : 1 < x := lt_of_le_of_ne hx.1 (fun e => by
    have hx0 : Q x = 0 := by simp [← e,Q]
    linarith)
  refine ⟨x,x1,fun y hy => ?_⟩
  by_cases h : y ≤ A
  · exact hm ⟨hy.le,h⟩
  · exact (upper (le_of_not_ge h)).trans hx2

end Polya

