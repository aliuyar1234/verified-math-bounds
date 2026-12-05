import MinimumOverlap.Cells

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

/-- Reflection of a uniform unit phase. -/
theorem phase_reflect (g : ℝ → ℝ) : (∫ v, g (1-v) ∂phaseMeasure) = ∫ v, g v ∂phaseMeasure := by
  change (∫ v in Icc (0:ℝ) 1, g (1-v)) = ∫ v in Icc (0:ℝ) 1, g v
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_sub_left]; simp

/-- For each offset the cell masses add up to the whole mass. -/
theorem cells_mass (n : ℕ) {d u : ℝ} (hd : 0 < d) (hu : u ∈ Icc 0 1)
    (f : ℝ → ℝ) (hi : Integrable f) (hs : Function.support f ⊆ Icc 0 (n*d)) :
    d * ∑ i ∈ Finset.range (n+1), cellMean f d i u = ∫ x, f x := by
  have H := grid_integral n hd (v := 1-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩ f hi hs
  rw [← H]
  congr 1; apply Finset.sum_congr rfl; intro i _
  unfold cellMean
  rw [← phase_reflect (fun v => f (d*(i+v-u)))]
  congr 1; funext v; congr 2; ring

private theorem inside_integrable (f : ℝ → ℝ) (hf : Measurable f) {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K)
    {n : ℕ} {d : ℝ} (hs : Function.support f ⊆ Icc 0 (n*d)) : Integrable f := by
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  exact (integrableOn_const (C := K) measure_Icc_lt_top.ne).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- The expected index-weighted cell sum recovers the first moment without a discretization error. -/
theorem cells_first_moment (n : ℕ) {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ) (hf : Measurable f)
    {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K) (hs : Function.support f ⊆ Icc 0 (n*d)) :
    d^2 * ∑ i ∈ Finset.range (n+1), (i:ℝ) * (∫ u, cellMean f d i u ∂phaseMeasure) = ∫ x, x*f x := by
  let E (F : ℝ × ℝ → ℝ) := ∫ p, F p ∂phaseMeasure.prod phaseMeasure
  let A (i : ℕ) (p : ℝ × ℝ) := f (d*(i+p.2-p.1))
  let U (p : ℝ × ℝ) := p.1
  let V (p : ℝ × ℝ) := p.2
  let X (i : ℕ) (p : ℝ × ℝ) := d*(i+V p-U p)
  let F (x : ℝ) := x*f x
  have hfI := inside_integrable f hf hb hs
  have hsF : Function.support F ⊆ Icc 0 (n*d) := by intro x hx; apply hs; intro h; exact hx (by simp [F,h])
  have hfF : ∀ x, ‖F x‖ ≤ (n*d)*K := by
    intro x; by_cases h : x ∈ Icc 0 (n*d)
    · change ‖x*f x‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg h.1]
      exact mul_le_mul h.2 (hb x) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hd.le)
    · have h0 : F x = 0 := by by_contra hn; exact h (hsF hn)
      rw [h0,norm_zero]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.le) ((norm_nonneg _).trans (hb 0))
  have hfFI := inside_integrable F (measurable_id.mul hf) hfF hsF
  have hbox : ∀ᵐ p ∂phaseMeasure.prod phaseMeasure, p ∈ (Icc (0:ℝ) 1) ×ˢ Icc (0:ℝ) 1 := by
    rw [phaseMeasure,Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hA (i : ℕ) : Integrable (A i) (phaseMeasure.prod phaseMeasure) :=
    (integrable_const K).mono' (hf.comp (measurable_const.mul ((measurable_const.add measurable_snd).sub measurable_fst))).aestronglyMeasurable (Filter.Eventually.of_forall fun _ => hb _)
  have hUA (i : ℕ) : Integrable (fun p => U p * A i p) (phaseMeasure.prod phaseMeasure) := by
    apply (hA i).bdd_mul (c := 1) measurable_fst.aestronglyMeasurable
    filter_upwards [hbox] with p hp; exact (abs_of_nonneg hp.1.1).le.trans hp.1.2
  have hVA (i : ℕ) : Integrable (fun p => V p * A i p) (phaseMeasure.prod phaseMeasure) := by
    apply (hA i).bdd_mul (c := 1) measurable_snd.aestronglyMeasurable
    filter_upwards [hbox] with p hp; exact (abs_of_nonneg hp.2.1).le.trans hp.2.2
  have hFA (i : ℕ) : Integrable (fun p => F (X i p)) (phaseMeasure.prod phaseMeasure) :=
    (integrable_const _).mono' ((measurable_id.mul hf).comp (measurable_const.mul ((measurable_const.add measurable_snd).sub measurable_fst))).aestronglyMeasurable (Filter.Eventually.of_forall fun _ => hfF _)
  have ha (i : ℕ) : E (A i) = ∫ u, cellMean f d i u ∂phaseMeasure := integral_prod (A i) (hA i)
  let μ1 := ∫ v, v ∂phaseMeasure
  have sumU : d * ∑ i ∈ Finset.range (n+1), E (fun p => U p * A i p) = μ1 * (∫ x, f x) := by
    simp only [E,fun i => integral_prod _ (hUA i)]
    rw [← integral_finsetSum _ (fun i _ => (hUA i).integral_prod_left),← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae; filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
    simp only [U,A,integral_const_mul,← Finset.mul_sum]
    rw [← cells_mass n hd hu f hfI hs]; unfold cellMean; ring
  have sumV : d * ∑ i ∈ Finset.range (n+1), E (fun p => V p * A i p) = μ1 * (∫ x, f x) := by
    simp only [E,fun i => integral_prod_symm _ (hVA i)]
    rw [← integral_finsetSum _ (fun i _ => (hVA i).integral_prod_right),← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae; filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with v hv
    simp only [V,A,integral_const_mul,← Finset.mul_sum]
    rw [← grid_integral n hd hv f hfI hs]; ring
  have sumF : d * ∑ i ∈ Finset.range (n+1), E (fun p => F (X i p)) = ∫ x, F x := by
    simp only [E,fun i => integral_prod_symm _ (hFA i)]
    rw [← integral_finsetSum _ (fun i _ => (hFA i).integral_prod_right),← integral_const_mul]
    conv_rhs => rw [← show (∫ _v : ℝ, (∫ x, F x) ∂phaseMeasure) = ∫ x, F x by simp]
    apply integral_congr_ae; filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with v hv
    exact grid_integral n hd hv F hfFI hsF
  have row (i : ℕ) : E (fun p => F (X i p)) = d*((i:ℝ)*E (A i) + E (fun p => V p*A i p) - E (fun p => U p*A i p)) := by
    have H (p : ℝ × ℝ) : F (X i p) = d*((i*A i p + V p*A i p)-U p*A i p) := by dsimp [A,F,X,V,U]; ring
    have hI : Integrable (fun p => (i:ℝ)*A i p) (phaseMeasure.prod phaseMeasure) := (hA i).const_mul _
    have hin : Integrable (fun p => (i:ℝ)*A i p + V p*A i p) (phaseMeasure.prod phaseMeasure) := hI.add (hVA i)
    simp only [E,H,integral_const_mul,integral_sub hin (hUA i),integral_add hI (hVA i)]
  simp_rw [row] at sumF
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib] at sumF
  simp_rw [ha] at sumF
  change _ = ∫ x, F x
  nlinarith only [sumF,congrArg (d * ·) (sumV.trans sumU.symm)]

def spin (f : ℝ → ℝ) (x : ℝ) := f x - otherColor f x

def firstMoment (f : ℝ → ℝ) := -(∫ x, (x-1)*spin f x)
def gridMoment (n : ℕ) (d : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ∑ i ∈ Finset.range (n+1), (-2*(2*i+1-n)/n^2) * cellSpin f d i u

theorem spin_properties {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1) : Measurable (spin f) ∧
    Function.support (spin f) ⊆ Icc 0 2 ∧ (∀ x, |spin f x| ≤ 1) ∧ (∫ x, spin f x) = 0 := by
  have hg : Measurable (otherColor f) := (measurable_const.sub hf).indicator measurableSet_Icc
  have hgs : Function.support (otherColor f) ⊆ Icc 0 2 := support_indicator_subset ..
  have integr (F : ℝ → ℝ) (hF : Measurable F) (hr : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
      (hS : Function.support F ⊆ Icc 0 2) : Integrable F :=
    inside_integrable (n := 2) (d := 1) F hF (fun x => (abs_of_nonneg (hr x).1).le.trans (hr x).2) (by simpa using hS)
  have fi := integr f hf hb hs
  have gi := integr _ hg (other_range hb) hgs
  refine ⟨hf.sub hg,?_,?_,?_⟩
  · intro x hx; by_contra hn
    have H : f x = 0 := by by_contra he; exact hn (hs he)
    exact hx (by simp [spin,otherColor,hn,H])
  · intro x; rw [abs_le]; dsimp [spin]; constructor <;> linarith [(hb x).1,(hb x).2,(other_range hb x).1,(other_range hb x).2]
  · have H : (∫ x, f x) + (∫ x, otherColor f x) = 2 := by
      rw [← integral_add fi gi]; simp_rw [color_sum hs]
      rw [board,integral_indicator_one measurableSet_Icc,Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    unfold spin; rw [integral_sub fi gi]; linarith

theorem cellSpin_eq_mean {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (d i u : ℝ) : cellSpin f d i u = cellMean (spin f) d i u := by
  have hg : Measurable (otherColor f) := (measurable_const.sub hf).indicator measurableSet_Icc
  have I (F : ℝ → ℝ) (hF : Measurable F) (hr : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
      Integrable (fun v => F (d*(i+v-u))) phaseMeasure := by
    apply (integrable_const 1).mono' (hF.comp (measurable_const.mul ((measurable_const.add measurable_id).sub measurable_const))).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun _ => (abs_of_nonneg (hr _).1).le.trans (hr _).2
  exact (integral_sub (I f hf hb) (I _ hg (other_range hb))).symm

theorem spin_balance {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1)
    {n : ℕ} {d u : ℝ} (hd : 0 < d) (hsize : (n:ℝ)*d=2) (hu : u ∈ Icc 0 1) :
    ∑ i ∈ Finset.range (n+1), cellSpin f d i u = 0 := by
  obtain ⟨ha,hS,hB,hI⟩ := spin_properties hf hs hb hm
  rw [← hsize] at hS
  have H := cells_mass n hd hu _ (inside_integrable _ ha hB hS) hS
  rw [hI,mul_eq_zero] at H
  simpa only [cellSpin_eq_mean hf hb] using H.resolve_left hd.ne'

theorem gridMoment_mean {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1) {n : ℕ} (hn : 0 < n)
    {d : ℝ} (hd : 0 < d) (hsize : (n:ℝ)*d=2) : (∫ u, gridMoment n d f u ∂phaseMeasure) = firstMoment f := by
  obtain ⟨ha,hS,hB,hI⟩ := spin_properties hf hs hb hm
  have hS' : Function.support (spin f) ⊆ Icc 0 (n*d) := hsize ▸ hS
  have ai := inside_integrable _ ha hB hS'
  have xa : Integrable (fun x => x*spin f x) := by
    apply inside_integrable (n := n) (d := d) _ (measurable_id.mul ha) (K := 2)
    · intro x; by_cases h : x ∈ Icc (0:ℝ) 2
      · change ‖x*spin f x‖ ≤ 2
        rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg h.1]; exact (mul_le_mul h.2 (hB x) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      · have hz : spin f x = 0 := by by_contra he; exact h (hS he)
        simp [hz]
    · intro x hx; apply hS'; intro he; exact hx (by simp [he])
  have eqh : firstMoment f = -(∫ x, x*spin f x) := by
    unfold firstMoment; simp_rw [sub_mul,one_mul]; rw [integral_sub xa ai,hI,sub_zero]
  have H := cells_first_moment n hd _ ha hB hS'
  have hmC (i : ℕ) : Integrable (cellMean (spin f) d i) phaseMeasure :=
    (integrable_const 1).mono' (measurable_cellMean ha ..).aestronglyMeasurable (Filter.Eventually.of_forall (norm_cellMean_le hB d i))
  have nz : (n:ℝ) ≠ 0 := by positivity
  have point : ∀ᵐ u ∂phaseMeasure, gridMoment n d f u = -d^2 * ∑ i ∈ Finset.range (n+1), (i:ℝ)*cellMean (spin f) d i u := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
    have bal := spin_balance hf hs hb hm hd hsize hu
    simp_rw [cellSpin_eq_mean hf hb] at bal
    have w (i : ℕ) : -2*(2*(i:ℝ)+1-n)/n^2 = -d^2*i + 2*(n-1)/n^2 := by
      field_simp; nlinarith only [congrArg (fun z : ℝ => z^2*i) hsize]
    simp only [gridMoment,cellSpin_eq_mean hf hb,w,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,bal,mul_zero,add_zero]
  rw [integral_congr_ae point,integral_const_mul,integral_finsetSum _ (fun i _ => (hmC i).const_mul _),eqh,← H]
  simp [integral_const_mul]

end
end MinimumOverlap
