import MinimumOverlap.Moment
import MinimumOverlap.PrimitiveSum

open MeasureTheory Set ProbabilityTheory
namespace MinimumOverlap
noncomputable section

/-- The normalized grid has unit cells. -/
def movingCell (a : ℝ → ℝ) (i : ℕ) (u : ℝ) := ∫ x in (i:ℝ)-u..i+1-u, a x

def movingPart (a : ℝ → ℝ) (i : ℕ) (u : ℝ) := ∫ x in (0:ℝ)..u, a (i-x)

def wrappedCell (a : ℝ → ℝ) (n i : ℕ) (u : ℝ) :=
  movingCell a i u + if i=0 then movingCell a n u else 0

private theorem cell_part (a : ℝ → ℝ) (ha : Integrable a) (i : ℕ) (u : ℝ) :
    movingCell a i u - movingCell a i 0 = movingPart a i u - movingPart a (i+1) u := by
  simp only [movingCell,movingPart,sub_zero,intervalIntegral.integral_comp_sub_left,Nat.cast_succ]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (f := a)
    (a := (i:ℝ)-u) (b := i) (c := i+1) ha.intervalIntegrable ha.intervalIntegrable
  have h2 := intervalIntegral.integral_add_adjacent_intervals (f := a)
    (a := (i:ℝ)-u) (b := i+1-u) (c := i+1) ha.intervalIntegrable ha.intervalIntegrable
  linarith

private theorem away_integral {a : ℝ → ℝ} {n : ℕ} (hs : Function.support a ⊆ Icc 0 n)
    {s t : ℝ} (hst : s ≤ t) (h : t ≤ 0 ∨ (n:ℝ) ≤ s) : (∫ x in s..t, a x) = 0 := by
  rw [intervalIntegral.integral_of_le hst,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  by_contra hn
  have H := hs hn
  rcases h with h | h <;> linarith [hx.1,hx.2,H.1,H.2]

private theorem parts_ends {a : ℝ → ℝ} {n : ℕ} (hs : Function.support a ⊆ Icc 0 n) {u : ℝ}
    (hu : u ∈ Icc 0 1) : movingPart a 0 u = 0 ∧ movingPart a (n+1) u = 0 := by
  simp only [movingPart,intervalIntegral.integral_comp_sub_left,sub_zero,Nat.cast_zero,Nat.cast_succ]
  exact ⟨away_integral hs (by linarith [hu.1]) (Or.inl le_rfl),away_integral hs (by linarith [hu.1]) (Or.inr (by linarith [hu.2]))⟩

private def velocity (a : ℝ → ℝ) (n i : ℕ) (v s : ℝ) :=
  if s ≤ v then a ((if i=0 then (n:ℝ) else i)-s) else a (i+1-s)

private theorem velocity_meas {a : ℝ → ℝ} (ha : Measurable a) (n i : ℕ) (v : ℝ) :
    Measurable (velocity a n i v) := by
  unfold velocity; exact Measurable.ite measurableSet_Iic (ha.comp (measurable_const.sub measurable_id)) (ha.comp (measurable_const.sub measurable_id))

private theorem velocity_bdd {a : ℝ → ℝ} (hb : ∀ x, |a x| ≤ 1) (n i : ℕ) (v s : ℝ) :
    |velocity a n i v s| ≤ 1 := by unfold velocity; split <;> apply hb

private theorem velocity_ii {a : ℝ → ℝ} (hm : Measurable a) (hb : ∀ x, |a x| ≤ 1) (n i : ℕ) (v s t : ℝ) :
    IntervalIntegrable (velocity a n i v) volume s t := by
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (velocity_meas hm n i v).aestronglyMeasurable
  exact Filter.Eventually.of_forall (velocity_bdd hb n i v)

private theorem velocity_mean {a : ℝ → ℝ} {n : ℕ} (hi : Integrable a) (hm : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) (hs : Function.support a ⊆ Icc 0 n) (i : ℕ) {v : ℝ} (hv : v ∈ Icc 0 1) :
    (∫ s in (0:ℝ)..1, velocity a n i v s) = wrappedCell a n i v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (velocity_ii hm hb n i v 0 v) (velocity_ii hm hb n i v v 1)]
  have left : (∫ s in 0..v, velocity a n i v s) = ∫ s in 0..v, a ((if i=0 then (n:ℝ) else i)-s) := by
    apply intervalIntegral.integral_congr; intro s hs'; rw [uIcc_of_le hv.1] at hs'; simp [velocity,hs'.2]
  have right : (∫ s in v..1, velocity a n i v s) = ∫ s in v..1, a (i+1-s) := by
    apply intervalIntegral.integral_congr_ae; filter_upwards with s hs'; rw [uIoc_of_le hv.2] at hs'; simp [velocity,not_le_of_gt hs'.1]
  rw [left,right,intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_sub_left]
  simp only [sub_zero,add_sub_cancel_right,wrappedCell,movingCell]
  by_cases h : i=0
  · subst i; simp only [Nat.cast_zero,ite_true,zero_sub,zero_add]
    have hL := away_integral hs (s := -v) (t := 0) (by linarith [hv.1]) (Or.inl le_rfl)
    have hR := away_integral hs (s := n) (t := n+1-v) (by linarith [hv.2]) (Or.inr le_rfl)
    have h1 := intervalIntegral.integral_add_adjacent_intervals (f := a) (a := -v) (b := 0) (c := 1-v) hi.intervalIntegrable hi.intervalIntegrable
    have h2 := intervalIntegral.integral_add_adjacent_intervals (f := a) (a := n-v) (b := n) (c := n+1-v) hi.intervalIntegrable hi.intervalIntegrable
    linarith
  · simp only [h,ite_false,add_zero]
    exact intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable

private theorem velocity_sum (a : ℝ → ℝ) {n : ℕ} (hn : 0 < n) (v s : ℝ) :
    ∑ i ∈ Finset.range n, velocity a n i v s = ∑ i ∈ Finset.range n, a (i+1-s) := by
  unfold velocity; by_cases h : s ≤ v
  · simp only [h,ite_true]; obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Finset.sum_range_succ',Finset.sum_range_succ (fun i : ℕ => a (i+1-s))]
    simp
  · simp [h]

/-- Integral of the sum of spins encountered at all moving boundaries. -/
def totalPart (a : ℝ → ℝ) (n : ℕ) (u : ℝ) := ∑ i ∈ Finset.range n, movingPart a (i+1) u

/-- The centered moment changes by the sum of boundary primitives, with coefficient `-4/n²`. -/
theorem moment_displacement (a : ℝ → ℝ) (hi : Integrable a) {n : ℕ} (hs : Function.support a ⊆ Icc 0 n)
    {u : ℝ} (hu : u ∈ Icc 0 1) :
    (∑ i ∈ Finset.range (n+1), (-2*(2*i+1-n)/n^2) * movingCell a i u) -
      (∑ i ∈ Finset.range (n+1), (-2*(2*i+1-n)/n^2) * movingCell a i 0) =
      (-4/n^2)*totalPart a n u := by
  let w (i : ℕ) : ℝ := -2*(2*i+1-n)/n^2
  change (∑ i ∈ _, w i * _) - (∑ i ∈ _, w i * _) = _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub,cell_part a hi,mul_sub]
  rw [Finset.sum_sub_distrib,Finset.sum_range_succ' (fun i => w i*movingPart a i u),
    Finset.sum_range_succ (fun i => w i*movingPart a (i+1) u)]
  obtain ⟨h0,hN⟩ := parts_ends hs hu
  rw [h0,hN,mul_zero,mul_zero,add_zero,add_zero,← Finset.sum_sub_distrib,totalPart,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; dsimp [w]; push_cast; ring

/-- Sharp variance at any fixed partition phase. The switch at `v` only permutes
the boundary velocities and gives each primitive the mean of its wrapped cell. -/
theorem totalPart_variance (a : ℝ → ℝ) (hi : Integrable a) (hm : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) {n : ℕ} (hn : 0 < n) (hs : Function.support a ⊆ Icc 0 n)
    (hzero : (∫ x, a x) = 0) {v : ℝ} (hv : v ∈ Icc 0 1) :
    Real.sqrt 48 * Real.sqrt (variance (totalPart a n) phaseMeasure) ≤
      ∑ i : Fin n, (1 - (wrappedCell a n i v)^2) := by
  let G (i : Fin n) := velocity a n i v
  let B (i : Fin n) := wrappedCell a n i v
  let X (i : Fin n) (t : ℝ) := (∫ u in (0:ℝ)..t, G i u) - t*B i
  have I (i : Fin n) (s t : ℝ) : IntervalIntegrable (G i) volume s t := velocity_ii hm hb n i v s t
  have meanG (i : Fin n) : (∫ u in (0:ℝ)..1, G i u) = B i := velocity_mean hi hm hb hs i hv
  have bounds (i : Fin n) : |B i| ≤ 1 := by
    rw [← meanG]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (f := G i) (a := 0) (b := 1) (C := 1) (fun u _ => velocity_bdd hb n i v u)).trans_eq (by norm_num)
  have ac (i : Fin n) : AbsolutelyContinuousOnInterval (X i) 0 1 := by
    have H := (I i 0 1).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    have idac : AbsolutelyContinuousOnInterval (fun t : ℝ => t) 0 1 :=
      (contDiffOn_id (n := 1)).absolutelyContinuousOnInterval
    have hc := idac.const_mul (B i)
    simpa only [X,mul_comm (B i)] using H.fun_sub hc
  have closed (i : Fin n) : X i 0 = X i 1 := by simp [X,meanG]
  have slope (i : Fin n) : ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → -(1+B i) ≤ deriv (X i) x ∧ deriv (X i) x ≤ 1-B i := by
    filter_upwards [(I i 0 1).ae_hasDerivAt_integral] with x hx h1
    have H := hx (by rwa [uIcc_of_le zero_le_one]) 0 (by simp)
    have hx' : HasDerivAt (X i) (G i x - 1*B i) x := H.sub ((hasDerivAt_id x).mul_const (B i))
    rw [hx'.deriv,one_mul]
    obtain ⟨hl,hu⟩ := abs_le.mp (velocity_bdd hb n i v x)
    change - (1 + B i) ≤ velocity a n i v x - B i ∧ _
    change -(1+B i) ≤ velocity a n i v x - B i ∧ velocity a n i v x - B i ≤ 1-B i
    constructor <;> linarith
  have primitive (t : ℝ) : (∑ i : Fin n, ∫ s in (0:ℝ)..t, G i s) = totalPart a n t := by
    rw [← intervalIntegral.integral_finsetSum (fun i _ => I i 0 t)]
    unfold totalPart movingPart
    have hi0 (i : ℕ) : IntervalIntegrable (fun s : ℝ => a ((i+1:ℕ)-s)) volume 0 t := by
      exact (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (Filter.Eventually.of_forall fun _ => hb _)
    rw [← intervalIntegral.integral_finsetSum (fun i _ => hi0 i)]
    apply intervalIntegral.integral_congr; intro s _; dsimp only [G]
    rw [Fin.sum_univ_eq_sum_range (fun i => velocity a n i v s),velocity_sum a hn]; simp
  have sB : ∑ i, B i = 0 := by
    simp_rw [← meanG]; rw [primitive,totalPart]; unfold movingPart
    simp only [intervalIntegral.integral_comp_sub_left,Nat.cast_succ,add_sub_cancel_right,sub_zero]
    have eq := intervalIntegral.sum_integral_adjacent_intervals (f := a) (a := fun j : ℕ => (j:ℝ)) (n := n) (fun _ _ => hi.intervalIntegrable)
    push_cast at eq; rw [eq,intervalIntegral.integral_of_le (Nat.cast_nonneg _),← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by by_contra he; exact hx (hs he)),hzero]
  have eq (t : ℝ) : (∑ i, X i t) = totalPart a n t := by
    simp only [X,Finset.sum_sub_distrib,primitive,← Finset.mul_sum,sB,mul_zero,sub_zero]
  have H := primitive_sum_bound X B bounds ac closed slope
  simpa only [eq] using H

end
end MinimumOverlap
