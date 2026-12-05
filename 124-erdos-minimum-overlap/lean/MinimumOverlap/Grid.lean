import MinimumOverlap.Refinement

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

/-- The average of the colour over grid cell `i`, with phase `u`. -/
def cellMean (f : ℝ → ℝ) (d i u : ℝ) : ℝ :=
  ∫ v, f (d*(i+v-u)) ∂phaseMeasure

private theorem boundedInt {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hm : Measurable f) {K : ℝ} (hb : ∀ a, ‖f a‖ ≤ K) : Integrable f μ :=
  (integrable_const K).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)

private theorem avgBound (f : ℝ → ℝ) {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K) :
    ‖∫ x, f x ∂phaseMeasure‖ ≤ K :=
  (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const K)
    (Filter.Eventually.of_forall hb)).trans_eq (by simp))

theorem measurable_cellMean {f : ℝ → ℝ} (hm : Measurable f) (d i : ℝ) :
    Measurable (cellMean f d i) := by
  have h : Measurable (fun p : ℝ × ℝ => f (d*(i+p.2-p.1))) :=
    hm.comp (measurable_const.mul ((measurable_const.add measurable_snd).sub measurable_fst))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := phaseMeasure)).measurable

theorem norm_cellMean_le {f : ℝ → ℝ} {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K) (d i u : ℝ) :
    ‖cellMean f d i u‖ ≤ K := avgBound _ (fun _ => hb _)

/-- As the grid translates through one cell width, the sampled cells cover the board once. -/
theorem grid_integral (n : ℕ) {d v : ℝ} (hd : 0 < d) (hv : v ∈ Icc 0 1)
    (f : ℝ → ℝ) (hi : Integrable f) (hs : Function.support f ⊆ Icc 0 (n*d)) :
    d * ∑ i ∈ Finset.range (n+1), (∫ u, f (d*(i+v-u)) ∂phaseMeasure) = ∫ x, f x := by
  let a (i : ℕ) : ℝ := d*(i+v-1)
  have cell (i : ℕ) : d * (∫ u, f (d*(i+v-u)) ∂phaseMeasure) = ∫ x in a i..a (i+1), f x := by
    change d * (∫ u in Icc (0:ℝ) 1, f (d*(i+v-u))) = _
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_comp_sub_mul f hd.ne',smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]
    congr 1 <;> dsimp [a] <;> push_cast <;> ring
  rw [Finset.mul_sum]
  simp_rw [cell]
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hi.intervalIntegrable)]
  have hl : a 0 ≤ 0 := by dsimp [a]; simp only [Nat.cast_zero,zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith [hv.2])
  have hu : n*d ≤ a (n+1) := by dsimp [a]; push_cast; nlinarith [mul_nonneg hd.le hv.1]
  rw [intervalIntegral.integral_of_le (hl.trans ((mul_nonneg (Nat.cast_nonneg _) hd.le).trans hu)),← integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hn
  exact hx ⟨hl.trans (hs hn).1, (hs hn).2.trans hu⟩

private theorem rotate (F : ℝ → ℝ → ℝ → ℝ)
    (hF : Measurable (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2)) {K : ℝ}
    (hb : ∀ u v w, ‖F u v w‖ ≤ K) :
    (∫ u, ∫ v, ∫ w, F u v w ∂phaseMeasure ∂phaseMeasure ∂phaseMeasure) =
      ∫ w, ∫ v, ∫ u, F u v w ∂phaseMeasure ∂phaseMeasure ∂phaseMeasure := by
  have swap (G : ℝ → ℝ → ℝ) (hG : Measurable (fun p : ℝ × ℝ => G p.1 p.2))
      (hg : ∀ u v, ‖G u v‖ ≤ K) :
      (∫ a, ∫ b, G a b ∂phaseMeasure ∂phaseMeasure) = ∫ b, ∫ a, G a b ∂phaseMeasure ∂phaseMeasure :=
    integral_integral_swap (boundedInt _ _ hG (fun p => hg p.1 p.2))
  calc
    _ = ∫ v, ∫ u, ∫ w, F u v w ∂phaseMeasure ∂phaseMeasure ∂phaseMeasure :=
      swap _ (hF.stronglyMeasurable.integral_prod_right' (ν := phaseMeasure)).measurable
        (fun u v => avgBound _ (hb u v))
    _ = ∫ v, ∫ w, ∫ u, F u v w ∂phaseMeasure ∂phaseMeasure ∂phaseMeasure := by
      apply integral_congr_ae; filter_upwards with v
      exact swap _ (hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)) (fun u w => hb u v w)
    _ = _ := by
      have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => F p.2 p.1.1 p.1.2) :=
        hF.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
      exact swap _ (hm.stronglyMeasurable.integral_prod_right' (ν := phaseMeasure)).measurable
        (fun v w => avgBound _ (fun u => hb u v w))

/-- Exact random-offset cell identity, valid also for signed lags and arbitrary bounded colours. -/
theorem grid_correlation (n : ℕ) {d : ℝ} (hd : 0 < d) (j : ℝ) (f g : ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hi : Integrable f)
    (hs : Function.support f ⊆ Icc 0 (n*d)) {K L : ℝ} (hK : ∀ x, ‖f x‖ ≤ K) (hL : ∀ x, ‖g x‖ ≤ L) :
    smoothLag (fun t => ∫ x, f x * g (x+t)) d j = d * ∑ i ∈ Finset.range (n+1),
      ∫ u, cellMean f d i u * cellMean g d (i+j) u ∂phaseMeasure := by
  let F (i : ℕ) (u v w : ℝ) := f (d*(i+v-u)) * g (d*((i+j)+w-u))
  have hF (i : ℕ) : Measurable (fun p : (ℝ × ℝ) × ℝ => F i p.1.1 p.1.2 p.2) := by
    dsimp [F]; fun_prop
  have hb (i : ℕ) (u v w : ℝ) : ‖F i u v w‖ ≤ K*L := by
    unfold F; rw [norm_mul]; exact mul_le_mul (hK _) (hL _) (norm_nonneg _) ((norm_nonneg _).trans (hK 0))
  have eqcell (i : ℕ) : (∫ u, cellMean f d i u * cellMean g d (i+j) u ∂phaseMeasure) =
      ∫ w, ∫ v, ∫ u, F i u v w ∂phaseMeasure ∂phaseMeasure ∂phaseMeasure := by
    rw [← rotate (F i) (hF i) (hb i)]
    apply integral_congr_ae; filter_upwards with u
    unfold cellMean F
    simp_rw [integral_const_mul,integral_mul_const]
  simp_rw [eqcell]
  have hm (i : ℕ) : Measurable (fun p : (ℝ × ℝ) × ℝ => F i p.2 p.1.2 p.1.1) :=
    (hF i).comp ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_fst))
  have hmean (i : ℕ) : Measurable (fun p : ℝ × ℝ => ∫ u, F i u p.2 p.1 ∂phaseMeasure) :=
    ((hm i).stronglyMeasurable.integral_prod_right' (ν := phaseMeasure)).measurable
  have mb (i : ℕ) (w v : ℝ) : ‖∫ u, F i u v w ∂phaseMeasure‖ ≤ K*L := avgBound _ (fun u => hb i u v w)
  rw [← integral_finsetSum _ (fun i _ => boundedInt phaseMeasure _
    (((hmean i).stronglyMeasurable.integral_prod_right' (ν := phaseMeasure)).measurable)
    (fun w => avgBound _ (mb i w))),← integral_const_mul]
  unfold smoothLag phaseMean
  apply integral_congr_ae; filter_upwards with w
  rw [← integral_finsetSum _ (fun i _ => boundedInt phaseMeasure (fun v => ∫ u, F i u v w ∂phaseMeasure)
    ((hmean i).comp (measurable_prodMk_left (x := w))) (mb i w)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with v hv
  let P (x : ℝ) := f x * g (x+d*(j+w-v))
  have hp : Integrable P := by
    apply (hi.norm.const_mul L).mono'
    · exact (hf.mul (hg.comp (measurable_id.add measurable_const))).aestronglyMeasurable
    · filter_upwards with x
      dsimp [P]; rw [abs_mul,mul_comm L]; exact mul_le_mul_of_nonneg_left (hL _) (abs_nonneg _)
  have hs' : Function.support P ⊆ Icc 0 (n*d) := by
    apply Set.Subset.trans _ hs
    intro x hx hzero; exact hx (by simp [P,hzero])
  rw [← grid_integral n hd hv P hp hs']
  congr 1; apply Finset.sum_congr rfl; intro i _
  apply integral_congr_ae; filter_upwards with u
  dsimp [F,P]; congr 2; ring

end
end MinimumOverlap
