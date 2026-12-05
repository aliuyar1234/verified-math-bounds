import Mathlib.Analysis.Real.Pi.Bounds
import MinimumOverlap.PhysicalVariance
import MinimumOverlap.Profile
import MinimumOverlap.ScalarData

open MeasureTheory ProbabilityTheory Set
namespace MinimumOverlap
noncomputable section

private theorem wrapped_identity (f : ℝ → ℝ) {n : ℕ} (hn : 0<n) (d u : ℝ) :
    wrappedEnergy f n d u = (∑ i ∈ Finset.range (n+1), cellSpin f d i u ^2) +
      2*cellSpin f d 0 u*cellSpin f d n u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold wrappedEnergy wrappedSpin
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (cellSpin f d i u + if i=0 then cellSpin f d (k+1:ℕ) u else 0)^2)]
  rw [Finset.sum_range_succ (n := k+1),Finset.sum_range_succ' (n := k),Finset.sum_range_succ' (n := k)]
  simp; ring

private theorem phase_poly : (∫ u, u*(1-u) ∂phaseMeasure) = 1/6 := by
  change (∫ u in Icc (0:ℝ) 1, u*(1-u)) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [show ∀ u : ℝ, u*(1-u)=u-u^2 by intro; ring]
  have i1 : IntervalIntegrable (fun u : ℝ => u) volume 0 1 := continuous_id.intervalIntegrable ..
  have i2 : IntervalIntegrable (fun u : ℝ => u^2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable ..
  rw [intervalIntegral.integral_sub i1 i2,integral_id,integral_pow]; norm_num

theorem deficit_interval {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1) {n : ℕ} (hn : 0<n)
    {d : ℝ} (hd : 0<d) (hsize : (n:ℝ)*d=2) {M : ℝ} (hM : ∀ t, correlation f t ≤ M) :
    2*smoothLag (evenLag f) d 0 ≤ deficit f n d ∧
      deficit f n d ≤ 2*smoothLag (evenLag f) d 0+2/(3*n) := by
  obtain ⟨hMe,hS,hB,_⟩ := spin_properties hf hs hb hm
  have fin : Integrable f := by by_contra hn; rw [integral_undef hn] at hm; norm_num at hm
  have hnorm (i u : ℝ) : ‖cellSpin f d i u‖ ≤ 1 := by rw [cellSpin_eq_mean hf hb]; exact norm_cellMean_le hB d i u
  have hme (i : ℝ) : Measurable (cellSpin f d i) := (measurable_cellMean hf ..).sub (measurable_cellMean ((measurable_const.sub hf).indicator measurableSet_Icc) ..)
  have sqI (i : ℕ) : Integrable (fun u => cellSpin f d i u ^2) phaseMeasure := by
    apply (integrable_const 1).mono' ((hme i).pow_const 2).aestronglyMeasurable
    filter_upwards with u; rw [norm_pow]; simpa using pow_le_pow_left₀ (norm_nonneg _) (hnorm i u) 2
  let E (u : ℝ) := cellSpin f d 0 u * cellSpin f d n u
  have ei : Integrable E phaseMeasure := by
    apply (integrable_const 1).mono' ((hme 0).mul (hme n)).aestronglyMeasurable
    filter_upwards with u; change ‖cellSpin f d 0 u*cellSpin f d n u‖ ≤ 1
    rw [norm_mul]; simpa using mul_le_mul (hnorm 0 u) (hnorm n u) (norm_nonneg _) zero_le_one
  have eb (u : ℝ) (hu : u ∈ Icc 0 1) : |E u| ≤ u*(1-u) := by
    have H0 := cellSpin_bound hf hs hb d 0 u
    have Hn := cellSpin_bound hf hs hb d n u
    have ec := board_mean hn hd hsize hu (Nat.zero_le n)
    simp only [Nat.cast_zero] at ec
    rw [ec] at H0
    rw [board_mean hn hd hsize hu (le_refl n)] at Hn
    simp only [capacity,ite_true] at H0; simp only [capacity,hn.ne',ite_false,ite_true] at Hn
    exact (abs_mul ..).le.trans ((mul_le_mul H0 Hn (abs_nonneg _) (by linarith [hu.2])).trans_eq (mul_comm ..))
  have ep : |∫ u, E u ∂phaseMeasure| ≤ 1/6 := by
    apply (norm_integral_le_integral_norm E).trans
    rw [← phase_poly]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu using eb u hu
  have whole : (∫ u, wrappedEnergy f n d u ∂phaseMeasure) = (n:ℝ)-1/3-2*n*smoothLag (correlation f) d 0 + 2*(∫ u,E u ∂phaseMeasure) := by
    have row (u : ℝ) : wrappedEnergy f n d u = (∑ i ∈ Finset.range (n+1), cellSpin f d i u ^2) + 2*E u := by rw [wrapped_identity f hn]; dsimp [E]; ring
    simp_rw [row]
    rw [integral_add (integrable_finsetSum _ (fun i _ => sqI i)) (ei.const_mul 2),integral_const_mul,integral_finsetSum _ (fun i _ => sqI i),grid_spin_energy hf fin hs hb hn hd hsize]
  unfold deficit; rw [whole,smooth_even_profile hf hb hM,neg_zero]
  obtain ⟨hl,hu⟩ := abs_le.mp ep
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  constructor <;> field_simp [npos.ne'] <;> linarith

theorem deficit_unit {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d) (hsize : (n:ℝ)*d=2) :
    0 ≤ deficit f n d ∧ deficit f n d ≤ 1 := by
  have nn (u : ℝ) : 0 ≤ wrappedEnergy f n d u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cap (u : ℝ) (hu : u ∈ Icc 0 1) (i : Fin n) : |wrappedSpin f n d i u| ≤ 1 := by
    have H := cellSpin_bound hf hs hb d i u
    have E := board_mean hn hd hsize hu i.isLt.le
    rw [E] at H
    by_cases hz : i.val = 0
    · have Hn := cellSpin_bound hf hs hb d n u
      rw [board_mean hn hd hsize hu le_rfl] at Hn
      simp [capacity,hz,hn.ne'] at H Hn
      simp only [wrappedSpin,hz,ite_true,Nat.cast_zero]
      exact (abs_add_le ..).trans (by linarith)
    · simp [wrappedSpin,capacity,hz,(Nat.ne_of_lt i.isLt)] at H ⊢; exact H
  have upper : (∫ u, wrappedEnergy f n d u ∂phaseMeasure) ≤ (n:ℝ) := by
    apply (integral_mono_of_nonneg (Filter.Eventually.of_forall nn) (integrable_const (n:ℝ)) _).trans_eq (by simp)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
    calc
      _ ≤ ∑ _i : Fin n, (1:ℝ)^2 := Finset.sum_le_sum (fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (cap u hu i) 2)
      _ = _ := by simp
  have np : (0:ℝ)<n := by exact_mod_cast hn
  unfold deficit
  exact ⟨sub_nonneg.mpr ((div_le_one np).mpr upper),sub_le_self _ (div_nonneg (integral_nonneg nn) np.le)⟩

/-- The sharp estimate also implies the variance and energy inequality used by the source matrix. -/
theorem grid_bessel_bound {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1) {n : ℕ} (hn : 0<n)
    {d : ℝ} (hd : 0<d) (hsize : (n:ℝ)*d=2) :
    variance (gridMoment n d f) phaseMeasure ≤ 4 * deficit f n d / (Real.pi^2*n^2) := by
  let z := deficit f n d
  obtain ⟨hz0,hz1⟩ := deficit_unit hf hs hb hn hd hsize
  have sharp := gridMoment_variance hf hs hb hm hn hd hsize
  apply sharp.trans
  have hp := Real.pi_lt_d2
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hp2 : Real.pi^2 ≤ 12 := by nlinarith [Real.pi_pos,mul_nonneg (show 0 ≤ 3.15-Real.pi by linarith) (show 0 ≤ 3.15+Real.pi by positivity)]
  have P := mul_le_mul_of_nonneg_left hp2 (sq_nonneg (deficit f n d))
  have Q : (deficit f n d)^2 ≤ deficit f n d := by nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz1)]
  nlinarith only [mul_le_mul_of_nonneg_right P (sq_nonneg (n:ℝ)),mul_le_mul_of_nonneg_right Q (sq_nonneg (n:ℝ))]

end
end MinimumOverlap
