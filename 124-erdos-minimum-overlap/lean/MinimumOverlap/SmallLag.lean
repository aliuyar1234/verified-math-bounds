import MinimumOverlap.Refinement

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

private abbrev square := phaseMeasure.prod phaseMeasure

private theorem boxInt (F : ℝ × ℝ → ℝ) (hf : Measurable F) {K : ℝ}
    (hb : ∀ p, ‖F p‖ ≤ K) : Integrable F square :=
  (integrable_const K).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- The diagonal has area zero, and exchanging phases exchanges the two triangles. -/
private theorem triangle_integral (F : ℝ × ℝ → ℝ) (hf : Measurable F) {K : ℝ}
    (hb : ∀ p, ‖F p‖ ≤ K) (hs : ∀ x y, F (x,y) = F (y,x)) :
    ∫ p, F p ∂square = 2 * ∫ u, (∫ v in 0..u, F (u,v)) ∂phaseMeasure := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let A := S.indicator F
  have hA : Integrable A square := (boxInt F hf hb).indicator hS
  have hswa : Integrable (fun p : ℝ × ℝ => A p.swap) square := hA.swap
  have hn : ∀ᵐ p ∂square, p.2 ≠ p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_fst).compl).mpr
    apply Filter.Eventually.of_forall
    intro u
    change ∀ᵐ v ∂volume.restrict (Icc (0:ℝ) 1), v ∉ ({u} : Set ℝ)
    exact measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  have split : (∫ p, F p ∂square) = (∫ p, A p + A p.swap ∂square) := by
    apply integral_congr_ae
    filter_upwards [hn] with p hp
    rcases lt_or_gt_of_ne hp with h | h
    · simp [A,S,h.le,not_le_of_gt h]
    · simpa [A,S,h.le,not_le_of_gt h,Prod.swap] using hs p.1 p.2
  rw [split, integral_add hA hswa,integral_prod_swap,integral_prod _ hA, two_mul]
  congr 1 <;> apply integral_congr_ae <;> filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
  all_goals
    have H : (fun y => A (u,y)) = (Iic u).indicator (fun y => F (u,y)) := by ext v; rfl
    have HI : Iic u ∩ Icc (0:ℝ) 1 = Icc 0 u := by ext z; simp; grind [hu.2]
    rw [H, phaseMeasure, integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      HI, integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hu.1]

private theorem minimum_spacing (f : ℝ → ℝ) (hf : Measurable f) {K : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ K) :
    (∫ p, f (min p.1 p.2) ∂square) = (∫ p, f |p.1-p.2| ∂square) := by
  rw [triangle_integral (fun p => f (min p.1 p.2)) (hf.comp (measurable_fst.min measurable_snd))
    (fun p => hb _) (by intro x y; simp [min_comm]),
    triangle_integral (fun p => f |p.1-p.2|) (hf.comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)))
      (fun p => hb _) (by intro x y; simp [abs_sub_comm])]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
  have L : (∫ v in 0..u, f (min u v)) = ∫ v in 0..u, f v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hu.1] at hv
    exact congrArg f (min_eq_right hv.2)
  have R : (∫ v in 0..u, f |u-v|) = ∫ v in 0..u, f (u-v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hu.1] at hv
    exact congrArg f (abs_of_nonneg (sub_nonneg.mpr hv.2))
  rw [L,R,intervalIntegral.integral_comp_sub_left]
  simp

private theorem one_lag (D : ℝ → ℝ) (hD : Measurable D) {K : ℝ} (hb : ∀ x, ‖D x‖ ≤ K)
    (he : ∀ x, D (-x) = D x) (hs : ∀ a b, 0 ≤ a → 0 ≤ b → D (a+b) ≤ D a+D b)
    (d : ℝ) (hd : 0 ≤ d) : smoothLag D d 1 ≤ 3 * smoothLag D d 0 := by
  let F (t : ℝ) := D (d*t)
  have hF : Measurable F := hD.comp (measurable_const.mul measurable_id)
  have hmin := minimum_spacing F hF (fun x => hb _)
  have I (g : ℝ × ℝ → ℝ) (h : Measurable g) : Integrable (fun p => F (g p)) square :=
    boxInt _ (hF.comp h) (fun _ => hb _)
  have hplus := I (fun p => p.1+p.2) (measurable_fst.add measurable_snd)
  have hsmall := I (fun p => min p.1 p.2) (measurable_fst.min measurable_snd)
  have habs := I (fun p => |p.1-p.2|) (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
  have phaseRefl (g : ℝ → ℝ) : (∫ v, g (1-v) ∂phaseMeasure) = ∫ v, g v ∂phaseMeasure := by
    change (∫ v in Icc (0:ℝ) 1, g (1-v)) = ∫ v in Icc (0:ℝ) 1, g v
    simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_comp_sub_left]; simp
  have one : smoothLag D d 1 = ∫ p, F (p.1+p.2) ∂square := by
    rw [integral_prod _ hplus]
    apply integral_congr_ae
    filter_upwards with u
    unfold phaseMean
    convert phaseRefl (fun v => F (u+v)) using 2
    funext v; dsimp [F]; congr 2; ring
  have zero : smoothLag D d 0 = ∫ p, F |p.1-p.2| ∂square := by
    rw [integral_prod _ habs]
    apply integral_congr_ae
    filter_upwards with u
    apply integral_congr_ae
    filter_upwards with v
    change D (d*(0+u-v)) = D (d*|u-v|)
    rw [zero_add]
    rcases abs_choice (u-v) with h | h
    · rw [h]
    · rw [h,mul_neg,he]
  rw [one,zero]
  have hmem : ∀ᵐ p ∂square, p ∈ (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1) := by
    rw [square,phaseMeasure,Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hle : (∫ p, F (p.1+p.2) ∂square) ≤ ∫ p, (F (min p.1 p.2) + F (min p.1 p.2)) + F |p.1-p.2| ∂square := by
    apply integral_mono_ae hplus ((hsmall.add hsmall).add habs)
    filter_upwards [hmem] with p hp
    have hm : 0 ≤ d*min p.1 p.2 := mul_nonneg hd (le_min hp.1.1 hp.2.1)
    have heq : d*(p.1+p.2) = (d*min p.1 p.2+d*min p.1 p.2)+d*|p.1-p.2| := by
      rcases le_total p.1 p.2 with h | h
      · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
    change D _ ≤ _
    rw [heq]
    exact (hs _ _ (add_nonneg hm hm) (mul_nonneg hd (abs_nonneg _))).trans
      (add_le_add (hs _ _ hm hm) le_rfl)
  have hsum : Integrable (fun p : ℝ × ℝ => F (min p.1 p.2) + F (min p.1 p.2)) square := hsmall.add hsmall
  rw [integral_add hsum habs,integral_add hsmall hsmall,hmin] at hle
  linarith

/-- The small-lag estimate used by every R2 lag program. -/
theorem smooth_small (D : ℝ → ℝ) (hD : Measurable D) {K : ℝ} (hb : ∀ x, ‖D x‖ ≤ K)
    (he : ∀ x, D (-x) = D x) (hs : ∀ a b, 0 ≤ a → 0 ≤ b → D (a+b) ≤ D a+D b)
    (d : ℝ) (hd : 0 ≤ d) (j : ℕ) (hj : 0 < j) :
    smoothLag D d j ≤ 3*j*smoothLag D d 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have H := one_lag D hD hb he hs d hd
  induction k with
  | zero => simpa using H
  | succ k ih =>
    have ht := smooth_triangle hD hb hs hd (j := ((k+1:ℕ):ℝ)) (k := 1) (by exact_mod_cast Nat.le_add_left 1 k) le_rfl
    specialize ih (by omega)
    push_cast at ht ih ⊢
    linarith

theorem profile_small_lag {f : ℝ → ℝ} (hm : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hmass : (∫ x, f x) = 1)
    {d : ℝ} (hd : 0 ≤ d) {j : ℕ} (hj : 0 < j) :
    smoothLag (evenLag f) d j ≤ 3*j*smoothLag (evenLag f) d 0 := by
  obtain ⟨hD,hB,hS⟩ := evenLag_properties hm hs hb hmass
  exact smooth_small _ hD hB (fun x => by simp [evenLag,add_comm]) hS d hd j hj

end
end MinimumOverlap
