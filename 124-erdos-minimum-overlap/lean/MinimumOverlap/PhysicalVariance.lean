import MinimumOverlap.Moving
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory ProbabilityTheory Set
namespace MinimumOverlap
noncomputable section

def wrappedSpin (f : ℝ → ℝ) (n : ℕ) (d : ℝ) (i : ℕ) (u : ℝ) :=
  cellSpin f d i u + if i=0 then cellSpin f d n u else 0

def wrappedEnergy (f : ℝ → ℝ) (n : ℕ) (d : ℝ) (u : ℝ) := ∑ i : Fin n, wrappedSpin f n d i u ^2

def deficit (f : ℝ → ℝ) (n : ℕ) (d : ℝ) := 1 - (∫ u, wrappedEnergy f n d u ∂phaseMeasure)/n

private theorem scaled_cell (a : ℝ → ℝ) (d : ℝ) (i : ℕ) (u : ℝ) :
    cellMean a d i u = movingCell (fun x => a (d*x)) i u := by
  unfold cellMean movingCell phaseMeasure
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have he (v : ℝ) : (i:ℝ)+v-u = ((i:ℝ)-u)+v := by ring
  simp_rw [he]
  have H := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := 1) (fun x => a (d*x)) ((i:ℝ)-u)
  simpa only [add_zero,show (i:ℝ)-u+1 = i+1-u by ring] using H

private theorem measurableSpin {f : ℝ → ℝ} (hf : Measurable f) (d i : ℝ) : Measurable (cellSpin f d i) :=
  (measurable_cellMean hf ..).sub (measurable_cellMean ((measurable_const.sub hf).indicator measurableSet_Icc) ..)

theorem wrapIntegrable {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (n : ℕ) (d : ℝ) (i : ℕ) : Integrable (fun u => wrappedSpin f n d i u ^2) phaseMeasure := by
  have hw : Measurable (wrappedSpin f n d i) := by
    unfold wrappedSpin; split
    · exact (measurableSpin hf d i).add (measurableSpin hf d n)
    · exact (measurableSpin hf d i).add measurable_const
  have bound (j u : ℝ) : ‖cellSpin f d j u‖ ≤ 1 := by
    rw [cellSpin_eq_mean hf hb]
    apply norm_cellMean_le
    intro x; rw [Real.norm_eq_abs,abs_le]; dsimp [spin]; constructor <;> linarith [(hb x).1,(hb x).2,(other_range hb x).1,(other_range hb x).2]
  apply (integrable_const 4).mono' (hw.pow_const 2).aestronglyMeasurable
  filter_upwards with u
  rw [norm_pow]; apply (pow_le_pow_left₀ (norm_nonneg _) (b := 2) _ 2).trans_eq (by norm_num)
  unfold wrappedSpin; split
  · exact (norm_add_le ..).trans (by linarith [bound i u,bound n u])
  · rw [add_zero]; linarith [bound i u]

/-- The sharp variance inequality for the moment of an admissible overlap profile. -/
theorem gridMoment_variance {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1) {n : ℕ} (hn : 0 < n)
    {d : ℝ} (hd : 0 < d) (hsize : (n:ℝ)*d=2) :
    variance (gridMoment n d f) phaseMeasure ≤ (deficit f n d)^2/(3*n^2) := by
  obtain ⟨hmS,hsS,hbS,hI⟩ := spin_properties hf hs hb hm
  let a := fun x => spin f (d*x)
  have ha : Measurable a := hmS.comp (measurable_const.mul measurable_id)
  have hB (x) : |a x| ≤ 1 := hbS _
  have hS : Function.support a ⊆ Icc 0 n := by
    intro x hx
    have H := hsS hx
    exact ⟨(mul_nonneg_iff_of_pos_left hd).mp H.1, (mul_le_mul_iff_right₀ hd).mp (H.2.trans_eq (by linarith only [hsize] : (2:ℝ)=d*n))⟩
  have Aint : Integrable a := by
    rw [← integrableOn_iff_integrable_of_support_subset hS]
    exact (integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne).mono' ha.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  have az : (∫ x, a x) = 0 := by unfold a; rw [Measure.integral_comp_mul_left, hI,smul_zero]
  have cellEq (i : ℕ) (u : ℝ) : movingCell a i u = cellSpin f d i u := by
    rw [cellSpin_eq_mean hf hb,scaled_cell]
  have hraw (v : ℝ) (hv : v ∈ Icc 0 1) := totalPart_variance a Aint ha hB hn hS az hv
  have Eint : Integrable (wrappedEnergy f n d) phaseMeasure :=
    integrable_finsetSum _ (fun i _ => wrapIntegrable hf hb n d i)
  have Sbound : Real.sqrt 48 * Real.sqrt (variance (totalPart a n) phaseMeasure) ≤
      (n:ℝ)*deficit f n d := by
    let L := Real.sqrt 48 * Real.sqrt (variance (totalPart a n) phaseMeasure)
    have H : (∫ _ : ℝ, L ∂phaseMeasure) ≤ ∫ v, (n:ℝ)-wrappedEnergy f n d v ∂phaseMeasure := by
      apply integral_mono_ae (integrable_const _) ((integrable_const _).sub Eint)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with v hv
      change L ≤ (n:ℝ) - wrappedEnergy f n d v
      simpa only [L,wrappedCell,cellEq,wrappedSpin,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,wrappedEnergy] using hraw v hv
    rw [integral_sub (integrable_const _) Eint] at H
    simp only [integral_const,probReal_univ,one_smul] at H
    unfold deficit; convert H using 1; field_simp [show (n:ℝ) ≠ 0 by positivity]
  have hg (u : ℝ) (hu : u ∈ Icc 0 1) : gridMoment n d f u = (-4/n^2)*totalPart a n u + gridMoment n d f 0 := by
    have H := moment_displacement a Aint hS hu; simp only [cellEq] at H
    change gridMoment n d f u - gridMoment n d f 0 = _ at H; linarith
  have acPart (i : ℕ) : AbsolutelyContinuousOnInterval (movingPart a i) 0 1 := by
    have hi : IntervalIntegrable (fun x : ℝ => a ((i:ℝ)-x)) volume 0 1 := (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (ha.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (Filter.Eventually.of_forall fun _ => hB _)
    exact hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have mPart : AEStronglyMeasurable (totalPart a n) phaseMeasure := by
    apply Finset.aestronglyMeasurable_fun_sum; intro i _
    have h : ContinuousOn (movingPart a (i+1)) (Icc 0 1) := by simpa [uIcc_of_le zero_le_one] using (acPart (i+1)).continuousOn
    exact h.aestronglyMeasurable measurableSet_Icc
  have ee : gridMoment n d f =ᵐ[phaseMeasure] (fun u => (-4/n^2)*totalPart a n u + gridMoment n d f 0) := (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).mono hg
  have eq := variance_congr ee
  rw [eq,variance_add_const (mPart.const_mul _),variance_const_mul]
  have K := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) Sbound 2
  rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (variance_nonneg _ _)] at K
  field_simp [show (n:ℝ) ≠ 0 by positivity]
  nlinarith only [K]

end
end MinimumOverlap
