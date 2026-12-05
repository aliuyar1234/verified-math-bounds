import MinimumOverlap.LeafModel

open MeasureTheory ProbabilityTheory Set
namespace MinimumOverlap.Certificate.Forms
noncomputable section

def Model.weights (m : Model) (j : ℕ) : ℝ := m.lag[j]?.getD 0

def Model.diagSlack (m : Model) (f : ℝ → ℝ) (d u : ℝ) : ℝ :=
  ∑ i : Fin (m.n+1), (m.diagonal[i.val]?.getD 0:ℝ)*((capacity m.n i u)^2-(cellSpin f d i u)^2)

private theorem objective_grid (m : Model) (hn : 0 < m.n) {d u : ℝ} (hd : 0 < d)
    (hsize : (m.n:ℝ)*d=2) (hu : u ∈ Icc 0 1) {f : ℝ → ℝ} (hf : Measurable f)
    (hs : Function.support f ⊆ Icc 0 2) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    value m.objective (aug u (fun i => cellSpin f d i u)) = 16*gridMixture m.n m.weights f d u := by
  rw [value_grid,gridMixture,← Fin.sum_univ_eq_sum_range]
  simp_rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => _ * cellMean f d _ u * cellMean (otherColor f) d k u)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro k _
  have P := (cell_colors hf hs hb d i u).1
  have Q := (cell_colors hf hs hb d k u).2
  rw [board_mean hn hd hsize hu (Nat.le_of_lt_succ i.isLt)] at P
  rw [board_mean hn hd hsize hu (Nat.le_of_lt_succ k.isLt)] at Q
  rw [← P,← Q]; unfold Model.weights; ring

private theorem offset_expect (m : Model) : (∫ u, m.offsetValue u ∂phaseMeasure) = (m.phase0:ℝ)+m.phase2/12 := by
  change (∫ u in Icc (0:ℝ) 1, (m.phase0:ℝ) + m.phase1*(u-1/2)+m.phase2*(u-1/2)^2) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have idI : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable ..
  have sqI : IntervalIntegrable (fun x : ℝ => x^2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable ..
  let a : ℝ := (m.phase0:ℝ)-m.phase1/2+m.phase2/4
  let b : ℝ := (m.phase1:ℝ)-m.phase2
  have he (u : ℝ) : (m.phase0:ℝ) + m.phase1*(u-1/2)+m.phase2*(u-1/2)^2 = a+b*u+m.phase2*u^2 := by dsimp [a,b]; ring
  simp_rw [he]
  rw [intervalIntegral.integral_add ((intervalIntegrable_const).add (idI.const_mul b)) (sqI.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (idI.const_mul b),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,integral_pow]
  dsimp [a,b]; norm_num; ring

private theorem moment_sum (n : ℕ) (hn : 0<n) (f : ℝ → ℝ) (d u : ℝ) :
    (∑ i ∈ Finset.range (n+1), (momentWeight n i:ℝ)*cellSpin f d i u) = (n:ℝ)^2*gridMoment n d f u := by
  rw [gridMoment,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  unfold momentWeight; push_cast; field_simp [show (n:ℝ) ≠ 0 by positivity]

/-- Integrating the checked residual gives the physical inequality in source units. -/
theorem model_expectation (m : Model) (hn : 0 < m.n) {d : ℝ} (hd : 0<d)
    (hsize : (m.n:ℝ)*d=2) {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1)
    (ps : ∀ x : ℕ → ℝ, 0 ≤ value m.remainder x) :
    (m.phase0:ℝ)+m.phase2/12+4*(∫ u, m.diagSlack f d u ∂phaseMeasure) +
      m.trace*((m.n:ℝ)-1/3-2*m.n*smoothLag (correlation f) d 0) -
      (m.square:ℝ)*m.n^4*(variance (gridMoment m.n d f) phaseMeasure + (firstMoment f)^2) +
      (m.linear:ℝ)*m.n^2*firstMoment f - m.energy*(∫ u, wrappedEnergy f m.n d u ∂phaseMeasure) ≤
      (16/d)*lagMixture m.n m.weights f d := by
  have fin : Integrable f := by by_contra h; rw [integral_undef h] at hm; norm_num at hm
  obtain ⟨_,_,spinB,_⟩ := spin_properties hf hs hb hm
  have zB (i u : ℝ) : ‖cellSpin f d i u‖ ≤ 1 := by rw [cellSpin_eq_mean hf hb]; exact norm_cellMean_le spinB d i u
  have zm (i : ℝ) : Measurable (cellSpin f d i) := (measurable_cellMean hf ..).sub (measurable_cellMean ((measurable_const.sub hf).indicator measurableSet_Icc) ..)
  have z2 (i : ℝ) : MemLp (cellSpin f d i) 2 phaseMeasure :=
    (memLp_top_of_bound (zm i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (zB i))).mono_exponent (by simp)
  have H2 : MemLp (gridMoment m.n d f) 2 phaseMeasure := by
    apply memLp_finsetSum; intro i _; exact (z2 i).const_mul _
  have ci (i : ℕ) : Integrable (fun u => (capacity m.n i u)^2) phaseMeasure := by
    unfold capacity; split_ifs
    · exact ((continuous_const.sub continuous_id).pow 2).continuousOn.integrableOn_Icc
    · exact (continuous_id.pow 2).continuousOn.integrableOn_Icc
    · exact integrable_const _
  have di : Integrable (m.diagSlack f d) phaseMeasure :=
    integrable_finsetSum _ (fun i _ => ((ci i).sub (z2 i).integrable_sq).const_mul _)
  let T (u : ℝ) := ∑ i : Fin (m.n+1), cellSpin f d i u ^2
  have ti : Integrable T phaseMeasure := integrable_finsetSum _ (fun i _ => (z2 i).integrable_sq)
  have ei : Integrable (wrappedEnergy f m.n d) phaseMeasure := integrable_finsetSum _ (fun i _ => wrapIntegrable hf hb m.n d i)
  have oi : Integrable m.offsetValue phaseMeasure := by
    apply ContinuousOn.integrableOn_Icc
    unfold Model.offsetValue; fun_prop
  have col (g : ℝ → ℝ) (hg : Measurable g) (hr : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (i : ℝ) : MemLp (cellMean g d i) 2 phaseMeasure :=
    (memLp_top_of_bound (measurable_cellMean hg ..).aestronglyMeasurable 1 (Filter.Eventually.of_forall (norm_cellMean_le (fun x => (abs_of_nonneg (hr x).1).le.trans (hr x).2) d i))).mono_exponent (by simp)
  have gi : Integrable (gridMixture m.n m.weights f d) phaseMeasure := by
    apply integrable_finsetSum; intro i _; apply integrable_finsetSum; intro k _
    exact ((col f hf hb i).const_mul _).integrable_mul (col _ ((measurable_const.sub hf).indicator measurableSet_Icc) (other_range hb) k)
  let S : ℝ := (m.square:ℝ)*m.n^4
  let L : ℝ := (m.linear:ℝ)*m.n^2
  have H := integral_mono_ae (μ := phaseMeasure)
    (((((oi.add (di.const_mul 4)).add (ti.const_mul (m.trace:ℝ))).sub (H2.integrable_sq.const_mul S)).add ((H2.integrable (by norm_num)).const_mul L)).sub (ei.const_mul (m.energy:ℝ)))
    (gi.const_mul 16) (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
      have bound (i : ℕ) : |cellSpin f d i u| ≤ capacity m.n i u := by
        by_cases hi : i ≤ m.n
        · simpa only [board_mean hn hd hsize hu hi] using cellSpin_bound hf hs hb d i u
        · simpa [capacity,show i ≠ 0 by omega,show i ≠ m.n by omega] using zB i u
      have pt := model_pointwise m hn u hu (fun i => cellSpin f d i u) bound (spin_balance hf hs hb hm hd hsize hu) (ps _)
      dsimp only at pt
      rw [moment_sum m.n hn,objective_grid m hn hd hsize hu hf hs hb] at pt
      change m.offsetValue u + 4*m.diagSlack f d u + m.trace*T u - S*gridMoment m.n d f u^2 + L*gridMoment m.n d f u - m.energy*wrappedEnergy f m.n d u ≤ _
      dsimp only [Model.diagSlack,T,S,L,wrappedEnergy,wrappedSpin]; convert pt using 1; ring)
  change (∫ x, m.offsetValue x + 4*m.diagSlack f d x + (m.trace:ℝ)*T x - S*gridMoment m.n d f x^2 + L*gridMoment m.n d f x - (m.energy:ℝ)*wrappedEnergy f m.n d x ∂phaseMeasure) ≤ _ at H
  have A := integral_add oi (di.const_mul 4)
  have B := integral_add (oi.add (di.const_mul 4)) (ti.const_mul (m.trace:ℝ))
  have C := integral_sub ((oi.add (di.const_mul 4)).add (ti.const_mul (m.trace:ℝ))) (H2.integrable_sq.const_mul S)
  have P := integral_add (((oi.add (di.const_mul 4)).add (ti.const_mul (m.trace:ℝ))).sub (H2.integrable_sq.const_mul S)) ((H2.integrable (by norm_num)).const_mul L)
  have Q := integral_sub ((((oi.add (di.const_mul 4)).add (ti.const_mul (m.trace:ℝ))).sub (H2.integrable_sq.const_mul S)).add ((H2.integrable (by norm_num)).const_mul L)) (ei.const_mul (m.energy:ℝ))
  simp only [Pi.sub_apply,Pi.add_apply] at A B C P Q
  rw [Q,P,C,B,A] at H
  simp only [integral_const_mul] at H
  have TE : (∫ u,T u ∂phaseMeasure) = (m.n:ℝ)-1/3-2*m.n*smoothLag (correlation f) d 0 := by
    rw [show (∫ u,T u ∂phaseMeasure) = _ from integral_finsetSum _ (fun i _ => (z2 (i:Fin (m.n+1))).integrable_sq),
      Fin.sum_univ_eq_sum_range (fun i : ℕ => ∫ u, cellSpin f d i u ^2 ∂phaseMeasure)]
    exact grid_spin_energy hf fin hs hb hn hd hsize
  have meanH := gridMoment_mean hf hs hb hm hn hd hsize
  have v := variance_eq_sub H2
  change _ = (∫ u,gridMoment m.n d f u ^2 ∂phaseMeasure) - _ at v
  rw [meanH] at v
  rw [weighted_grid_identity hf hs hb fin m.n hd hsize m.weights,show (16/d)*(d*_) = 16*(∫ u,gridMixture m.n m.weights f d u ∂phaseMeasure) by field_simp]
  rw [← TE,← offset_expect,← meanH]
  dsimp only [S,L] at H
  rw [meanH] at H ⊢
  rw [show variance (gridMoment m.n d f) phaseMeasure + firstMoment f^2 = (∫ u,gridMoment m.n d f u ^2 ∂phaseMeasure) by linarith only [v]]
  exact H

end
end MinimumOverlap.Certificate.Forms
