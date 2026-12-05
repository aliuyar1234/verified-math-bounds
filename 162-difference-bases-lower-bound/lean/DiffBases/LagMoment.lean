import DiffBases.SeedLower

open MeasureTheory Real Set

namespace DiffBases

noncomputable def lagMoment (L R z : ℝ) : ℝ :=
  if ‖(z:AddCircle L)‖ ≤ R then ‖(z:AddCircle L)‖^2 else 0

theorem lagMoment_measurable (L R : ℝ) : Measurable (lagMoment L R) := by
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const

theorem lagMoment_bounds {L R : ℝ} (_hR : 0 ≤ R) (z : ℝ) : 0 ≤ lagMoment L R z ∧ lagMoment L R z ≤ R^2 := by
  unfold lagMoment
  split_ifs with h
  · exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) h 2⟩
  · exact ⟨le_rfl,sq_nonneg _⟩

private theorem small_lag {L R z : ℝ} (hR : 0 < R) (hL : 1+R < L) (hz : |z| ≤ 1) :
    lagMoment L R z = (Icc (-R) R).indicator (fun z : ℝ ↦ z^2) z := by
  have hp : 0 < L := by linarith
  by_cases h : |z| ≤ L/2
  · have H := (AddCircle.norm_coe_eq_abs_iff (p:=L) (x:=z) hp.ne').mpr (by simpa [abs_of_pos hp] using h)
    unfold lagMoment
    rw [H,sq_abs]
    by_cases hm : z ∈ Icc (-R) R
    · simp [hm,abs_le.mpr hm]
    · simp [hm,show ¬|z| ≤ R from fun hh ↦ hm (abs_le.mp hh)]
  · have hnot : z ∉ Icc (-R) R := by intro hh; linarith [abs_le.mpr hh,not_le.mp h]
    have hn : R < ‖(z:AddCircle L)‖ := by
      rw [AddCircle.norm_eq]
      let k := round (L⁻¹*z)
      by_cases hk : k=0
      · change R < |z-(k:ℝ)*L|
        simp [hk]
        linarith [not_le.mp h]
      · have hk' : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |k| by have h := abs_pos.mpr hk; omega)
        have H := abs_sub_abs_le_abs_sub ((k:ℝ)*L) z
        rw [abs_mul,abs_of_pos hp,abs_sub_comm ((k:ℝ)*L) z] at H
        change R < |z-(k:ℝ)*L|
        linarith [mul_le_mul_of_nonneg_right hk' hp.le]
    simp [lagMoment,hnot,not_le_of_gt hn]

theorem lagMoment_baseline {L R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hL : 1+R < L) :
    (∫ z in Icc (-1:ℝ) 1, lagMoment L R z) = 2*R^3/3 := by
  have hsub : Icc (-R) R ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc (by linarith) hR1
  rw [setIntegral_congr_fun measurableSet_Icc (fun z hz ↦ small_lag hR hL (abs_le.mpr hz)),
    setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr hsub,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),integral_pow]
  norm_num; ring

private theorem folded_cos {w L : ℝ} {k : ℤ} (h : w*L=k*(2*π)) (z : ℝ) :
    cos (w*‖(z:AddCircle L)‖) = cos (w*z) := by
  rw [AddCircle.norm_eq]
  have H (a : ℝ) : cos (w*|a|) = cos (w*a) := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha,mul_neg,cos_neg]
  rw [H]
  let j := round (L⁻¹*z)
  change cos (w*(z-j*L)) = cos (w*z)
  rw [show w*(z-j*L) = w*z-((j*k:ℤ):ℝ)*(2*π) by push_cast; linear_combination -(j:ℝ)*h,
    cos_sub_int_mul_two_pi]

theorem lagMoment_deficit {w L R : ℝ} (hw : 0 < w) (hR : 0 < R) (hπ : w*R ≤ π)
    {k : ℤ} (hperiod : w*L=k*(2*π)) (z : ℝ) :
    (1-cos (w*R))*lagMoment L R z ≤ R^2*(1-cos (w*z)) := by
  by_cases h : ‖(z:AddCircle L)‖ ≤ R
  · let d := ‖(z:AddCircle L)‖
    have H := parabolic_loss_le hw hR (norm_nonneg (z:AddCircle L)) hπ
      ((mul_le_mul_of_nonneg_left h hw.le).trans hπ)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [window,max_eq_right (sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hR)).mpr hsq)),
      folded_cos hperiod,sub_sub_cancel] at H
    simp only [lagMoment,h,↓reduceIte]
    field_simp at H
    linarith
  · simp only [lagMoment,h,↓reduceIte,mul_zero]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (cos_le_one _))

/-- The nonnegative part of the correlation outside its baseline pays for
the excess of the exact short-arc second moment. -/
theorem short_lag_moment {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) {m L R w : ℝ} (hfloor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    (hR : 0 < R) (hR1 : R ≤ 1) (hL : 1+R < L) (hw : 0 < w) (hπ : w*R ≤ π)
    {k : ℤ} (hperiod : w*L=k*(2*π)) (hd : 0 < 1-cos (w*R)) :
    (∫ p : ℝ×ℝ, lagMoment L R (p.2-p.1) ∂(densityLaw f).prod (densityLaw f)) ≤
      2*m*R^3/3 + R^2*(∫ z, (1-cos (w*z))*excess f m z)/(1-cos (w*R)) := by
  let M := lagMoment L R
  let J := Icc (-1:ℝ) 1
  have hM := lagMoment_measurable L R
  have hb (z : ℝ) : ‖M z‖ ≤ R^2 := by
    obtain ⟨hh,h'⟩ := lagMoment_bounds (L:=L) hR.le z
    simpa [Real.norm_eq_abs,abs_of_nonneg hh,M] using h'
  rw [density_difference_law hf hint hnn hM hb]
  have hE : Integrable (excess f m) := (correlation_mass hint).1.sub
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
  have he := hE.bdd_mul hM.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hJ : MeasurableSet J := measurableSet_Icc
  have hMI : IntegrableOn M J volume :=
    (integrableOn_const measure_Icc_lt_top.ne : IntegrableOn (fun _ : ℝ ↦ R^2) J volume).mono'
      hM.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hbase : Integrable (J.indicator (fun z ↦ m*M z)) :=
    (show IntegrableOn (fun z ↦ m*M z) J volume from hMI.const_mul m).integrable_indicator hJ
  have hcost := hE.bdd_mul (show AEStronglyMeasurable (fun z : ℝ ↦ 1-cos (w*z)) by fun_prop)
    (Filter.Eventually.of_forall (fun z ↦ show |1-cos (w*z)| ≤ 2 from
      abs_le.mpr ⟨by linarith [cos_le_one (w*z)],by linarith [neg_one_le_cos (w*z)]⟩))
  have eqn (z : ℝ) : M z*correlation f z = J.indicator (fun z ↦ m*M z) z + M z*excess f m z := by
    change _ = _ + M z*(correlation f z-J.indicator (fun _ ↦ m) z)
    by_cases h : z ∈ J <;> simp [h]; ring
  have H := integral_mono_ae (he.const_mul (1-cos (w*R))) (hcost.const_mul (R^2)) (by
    filter_upwards [excess_nonneg hnn hfloor] with z hz
    simpa only [mul_assoc,M] using mul_le_mul_of_nonneg_right (lagMoment_deficit hw hR hπ hperiod z) hz)
  rw [integral_const_mul,integral_const_mul] at H
  change (∫ z, M z*correlation f z) ≤ _
  simp_rw [eqn]
  rw [integral_add hbase he,integral_indicator measurableSet_Icc,integral_const_mul,
    show (∫ z in J, M z) = 2*R^3/3 from lagMoment_baseline hR hR1 hL]
  rw [mul_comm (1-cos (w*R))] at H
  linarith [(le_div_iff₀ hd).mpr H]

end DiffBases
