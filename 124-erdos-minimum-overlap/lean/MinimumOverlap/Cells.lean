import MinimumOverlap.Grid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

abbrev board : ℝ → ℝ := (Icc (0:ℝ) 2).indicator 1

def cellSpin (f : ℝ → ℝ) (d i u : ℝ) : ℝ :=
  cellMean f d i u - cellMean (otherColor f) d i u

def capacity (n i : ℕ) (u : ℝ) := if i=0 then 1-u else if i=n then u else 1

theorem other_range {f : ℝ → ℝ} (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : ℝ) :
    0 ≤ otherColor f x ∧ otherColor f x ≤ 1 := by
  by_cases hx : x ∈ Icc (0:ℝ) 2
  · simp only [otherColor,indicator_of_mem hx]; constructor <;> linarith [(hb x).1,(hb x).2]
  · simp [otherColor,hx]

theorem color_sum {f : ℝ → ℝ} (hs : Function.support f ⊆ Icc 0 2) (x : ℝ) :
    f x + otherColor f x = board x := by
  by_cases hx : x ∈ Icc (0:ℝ) 2
  · simp [otherColor,board,hx]
  · have H : f x = 0 := by by_contra hn; exact hx (hs hn)
    simp [otherColor,board,hx,H]

private theorem cellInt {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (d i u : ℝ) : Integrable (fun v => f (d*(i+v-u))) phaseMeasure := by
  apply (integrable_const 1).mono' (hf.comp (measurable_const.mul ((measurable_const.add measurable_id).sub measurable_const))).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => (abs_of_nonneg (hb _).1).le.trans (hb _).2

/-- The expected board indicator in a boundary cell is the length it contains. -/
theorem board_mean {n : ℕ} (hn : 0 < n) {d u : ℝ} (hd : 0 < d) (hsize : (n:ℝ)*d=2)
    (hu : u ∈ Icc 0 1) {i : ℕ} (hi : i ≤ n) : cellMean board d i u = capacity n i u := by
  have hmem : ∀ᵐ v ∂phaseMeasure, v ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  unfold cellMean capacity
  split
  next h =>
    subst i
    have H : (∫ v, board (d*((0:ℕ)+v-u)) ∂phaseMeasure) =
        ∫ v, (Ici u).indicator (1:ℝ → ℝ) v ∂phaseMeasure := by
      apply integral_congr_ae; filter_upwards [hmem] with v hv
      have hs : d*(0+v-u) ∈ Icc 0 2 ↔ u ≤ v := by
        simp only [mem_Icc,zero_add,mul_nonneg_iff_of_pos_left hd,sub_nonneg]
        have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
        constructor
        · exact And.left
        · intro h; exact ⟨h,by nlinarith [mul_nonneg hd.le (show 0 ≤ (n:ℝ)-(v-u) by linarith [hv.2,hu.1])]⟩
      simp only [board,Nat.cast_zero,Set.indicator,Pi.one_apply,mem_Ici,hs]
    rw [H, phaseMeasure, integral_indicator_one measurableSet_Ici, Measure.real_def,
      Measure.restrict_apply measurableSet_Ici]
    have he : Ici u ∩ Icc (0:ℝ) 1 = Icc u 1 := by ext x; simp; grind [hu.1]
    rw [he, Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [hu.2])]
  next h0 =>
    split
    next h =>
      subst i
      have H : (∫ v, board (d*(n+v-u)) ∂phaseMeasure) =
          ∫ v, (Iic u).indicator (1:ℝ → ℝ) v ∂phaseMeasure := by
        apply integral_congr_ae; filter_upwards [hmem] with v hv
        have hs : d*(n+v-u) ∈ Icc 0 2 ↔ v ≤ u := by
          rw [mem_Icc,← hsize,mul_comm (n:ℝ) d,mul_le_mul_iff_right₀ hd,mul_nonneg_iff_of_pos_left hd]
          have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
          constructor <;> intro H
          · linarith [H.2]
          · exact ⟨by linarith [hu.2,hv.1],by linarith⟩
        simp only [board,Set.indicator,Pi.one_apply,mem_Iic,hs]
      rw [H,phaseMeasure,integral_indicator_one measurableSet_Iic,Measure.real_def,
        Measure.restrict_apply measurableSet_Iic]
      have he : Iic u ∩ Icc (0:ℝ) 1 = Icc 0 u := by ext x; simp; grind [hu.2]
      rw [he,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hu.1]
    next hen =>
      calc
        _ = ∫ _v : ℝ, (1:ℝ) ∂phaseMeasure := by
          apply integral_congr_ae; filter_upwards [hmem] with v hv
          have hi1 : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
          have hin : (i:ℝ)+1 ≤ n := by exact_mod_cast (show i+1 ≤ n by omega)
          have hm : d*(i+v-u) ∈ Icc 0 2 := ⟨mul_nonneg hd.le (by linarith [hu.2,hv.1]),
            by nlinarith [mul_nonneg hd.le (show 0 ≤ (n:ℝ)-(i+v-u) by linarith [hv.2,hu.1])]⟩
          simp [board,hm]
        _ = 1 := by simp

/-- The two cell colour means reconstruct the occupancy and signed spin. -/
theorem cell_colors {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (d i u : ℝ) :
    (2 * cellMean f d i u = cellMean board d i u + cellSpin f d i u) ∧
    (2 * cellMean (otherColor f) d i u = cellMean board d i u - cellSpin f d i u) := by
  have hg : Measurable (otherColor f) := (measurable_const.sub hf).indicator measurableSet_Icc
  have H : cellMean f d i u + cellMean (otherColor f) d i u = cellMean board d i u := by
    unfold cellMean
    rw [← integral_add (cellInt hf hb d i u) (cellInt hg (other_range hb) d i u)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => color_sum hs _)
  unfold cellSpin; constructor <;> linarith

theorem cellSpin_bound {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (d i u : ℝ) : |cellSpin f d i u| ≤ cellMean board d i u := by
  have ha : 0 ≤ cellMean f d i u := integral_nonneg fun _ => (hb _).1
  have hg : 0 ≤ cellMean (otherColor f) d i u := integral_nonneg fun _ => (other_range hb _).1
  have H := cell_colors hf hs hb d i u
  rw [abs_le]; constructor <;> linarith [H.1,H.2]

/-- The exact endpoint and interior second moments of the random cell lengths. -/
theorem capacity_energy {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.range (n+1), ∫ u, (capacity n i u)^2 ∂phaseMeasure) = (n:ℝ)-1/3 := by
  have first : (∫ u, (1-u)^2 ∂phaseMeasure) = (1:ℝ)/3 := by
    change (∫ u in Icc (0:ℝ) 1, (1-u)^2) = _
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^2),integral_pow]; norm_num
  have last : (∫ u, u^2 ∂phaseMeasure) = (1:ℝ)/3 := by
    change (∫ u in Icc (0:ℝ) 1, u^2) = _
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,integral_pow]; norm_num
  have H (i : ℕ) : (∫ u, (capacity n i u)^2 ∂phaseMeasure) =
      1 + (if i = 0 then (1:ℝ)/3-1 else 0) + (if i = n then (1:ℝ)/3-1 else 0) := by
    by_cases hz : i = 0
    · subst i; simp [capacity,hn.ne,first]
    · by_cases he : i = n
      · subst i; simp [capacity,hz,last]
      · simp [capacity,hz,he]
  simp_rw [H,Finset.sum_add_distrib]
  simp; ring

/-- The diagonal of the spin Gram matrix is fixed by the smoothed zero-lag overlap. -/
theorem grid_spin_energy {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f)
    (hs : Function.support f ⊆ Icc 0 2) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d) (hsize : (n:ℝ)*d=2) :
    ∑ i ∈ Finset.range (n+1), (∫ u, (cellSpin f d i u)^2 ∂phaseMeasure) =
      (n:ℝ)-1/3 - 2*n*smoothLag (correlation f) d 0 := by
  have hg : Measurable (otherColor f) := (measurable_const.sub hf).indicator measurableSet_Icc
  have hK (x : ℝ) : ‖f x‖ ≤ 1 := (abs_of_nonneg (hb x).1).le.trans (hb x).2
  have hL (x : ℝ) : ‖otherColor f x‖ ≤ 1 := (abs_of_nonneg (other_range hb x).1).le.trans (other_range hb x).2
  have hboard : Measurable board := measurable_one.indicator measurableSet_Icc
  have hbB (x : ℝ) : ‖board x‖ ≤ 1 := by by_cases h : x ∈ Icc (0:ℝ) 2 <;> simp [board,h]
  have capE (i : ℕ) (hi' : i ∈ Finset.range (n+1)) :
      (∫ u, cellMean f d i u * cellMean (otherColor f) d i u ∂phaseMeasure) =
      (1/4:ℝ)*((∫ u, (capacity n i u)^2 ∂phaseMeasure) - (∫ u, (cellSpin f d i u)^2 ∂phaseMeasure)) := by
    have hbnd (i u : ℝ) : ‖cellSpin f d i u‖ ≤ 2 := by
      exact (norm_sub_le ..).trans (by linarith [norm_cellMean_le hK d i u, norm_cellMean_le hL d i u])
    have I1 : Integrable (fun u => (cellMean board d i u)^2) phaseMeasure := by
      apply (integrable_const 1).mono' ((measurable_cellMean hboard ..).pow_const 2).aestronglyMeasurable
      filter_upwards with u; rw [norm_pow]; simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_cellMean_le hbB d i u) 2
    have I2 : Integrable (fun u => (cellSpin f d i u)^2) phaseMeasure := by
      apply (integrable_const 4).mono' (((measurable_cellMean hf d i).sub (measurable_cellMean hg d i)).pow_const 2).aestronglyMeasurable
      filter_upwards with u; rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (hbnd i u) 2).trans_eq (by norm_num)
    have A : (∫ u, (capacity n i u)^2 ∂phaseMeasure) = ∫ u, (cellMean board d i u)^2 ∂phaseMeasure := by
      apply integral_congr_ae; filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
      rw [board_mean hn hd hsize hu (Nat.le_of_lt_succ (Finset.mem_range.mp hi'))]
    rw [A,← integral_sub I1 I2,← integral_const_mul]
    apply integral_congr_ae; filter_upwards with u
    obtain ⟨H1,H2⟩ := cell_colors hf hs hb d i u
    nlinarith only [congrArg₂ (· * ·) H1 H2]
  have H := grid_correlation n hd 0 f (otherColor f) hf hg hi (hsize ▸ hs) hK hL
  change smoothLag (correlation f) d 0 = _ at H
  simp only [add_zero] at H
  rw [Finset.sum_congr rfl capE,← Finset.mul_sum,Finset.sum_sub_distrib,capacity_energy hn] at H
  have Q := congrArg ((n:ℝ) * ·) H
  rw [← mul_assoc,hsize] at Q
  linarith

end
end MinimumOverlap
