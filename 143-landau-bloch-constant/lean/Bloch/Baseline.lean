import Bloch.Distortion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Metric Filter Topology MeasureTheory
open scoped Interval

namespace Bloch

noncomputable def baseline (r : ℝ) : ℝ := (1 - Real.exp (-2*r/(1-r))) / 2

private theorem exponent_deriv {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun r : ℝ => -2*r/(1-r)) (-2/(1-x)^2) x := by
  convert! (((hasDerivAt_id x).const_mul (-2)).div ((hasDerivAt_id x).const_sub 1)
    (sub_pos.mpr hx).ne') using 1
  simp only [id_eq]
  ring

theorem baseline_deriv {x : ℝ} (hx : x < 1) : HasDerivAt baseline (density x) x := by
  convert! (((exponent_deriv hx).exp.const_sub 1).div_const 2) using 1
  dsimp [density]
  ring

private theorem density_deriv {x : ℝ} (hx : x < 1) :
    HasDerivAt density ((-2*x*Real.exp (-2*x/(1-x)))/(1-x)^4) x := by
  convert! (exponent_deriv hx).exp.div (((hasDerivAt_id x).const_sub 1).pow 2)
    (pow_ne_zero _ (sub_pos.mpr hx).ne') using 1
  simp only [id_eq, Pi.pow_apply]
  field_simp [(sub_pos.mpr hx).ne']
  ring

theorem density_antitone : AntitoneOn density (Ico 0 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _)
    (fun x hx => (density_deriv hx.2).continuousAt.continuousWithinAt)
  · intro x hx
    exact (density_deriv ((interior_subset hx : x ∈ Ico _ _).2)).hasDerivWithinAt
  · intro x hx
    have mem : x ∈ Ico (0 : ℝ) 1 := interior_subset hx
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) mem.1)
        (Real.exp_pos _).le) (by positivity)

theorem density_integral {l h : ℝ} (hlh : l ≤ h) (hh : h < 1) :
    ∫ t in l..h, density t = baseline h - baseline l := by
  have hd : ∀ t ∈ uIcc l h, t < 1 := by rw [uIcc_of_le hlh]; exact fun t ht => ht.2.trans_lt hh
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => baseline_deriv (hd t ht))
    (ContinuousOn.intervalIntegrable (fun t ht => (density_deriv (hd t ht)).continuousAt.continuousWithinAt) ..)

theorem baseline_limit : Tendsto baseline (𝓝[<] 1) (𝓝 (1/2)) := by
  have hleft : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun r : ℝ => 1-r) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hleft), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < 1-x
    exact sub_pos.mpr (show x < 1 from hx)
  have hi := tendsto_inv_nhdsGT_zero.comp hx
  have hn : Tendsto (fun r : ℝ => -2*r) (𝓝[<] 1) (𝓝 (-2)) := by
    simpa using (tendsto_const_nhds (x := (-2:ℝ))).mul
      hleft
  have he : Tendsto (fun r : ℝ => -2*r/(1-r)) (𝓝[<] 1) atBot := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_comm] using hi.atTop_mul_neg (by norm_num : (-2:ℝ) < 0) hn
  unfold baseline
  simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub (Real.tendsto_exp_atBot.comp he)).div_const 2

end Bloch
