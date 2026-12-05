import MinimumOverlap.Profile

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

/-- Signed source-lag weights are stored with index `j+n`. -/
def lagMixture (n : ℕ) (μ : ℕ → ℝ) (f : ℝ → ℝ) (d : ℝ) :=
  ∑ j ∈ Finset.range (2*n+1), μ j * smoothLag (correlation f) d (j-n)

/-- The same quantity before integration, with both cell indices on the board. -/
def gridMixture (n : ℕ) (μ : ℕ → ℝ) (f : ℝ → ℝ) (d u : ℝ) :=
  ∑ i ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1), μ (n+k-i) *
    cellMean f d i u * cellMean (otherColor f) d k u

private theorem cell_offboard {g : ℝ → ℝ} (hg : Function.support g ⊆ Icc 0 2)
    {n : ℕ} {d u : ℝ} (hd : 0 < d) (hsize : (n:ℝ)*d=2) (hu : u ∈ Icc 0 1)
    (k : ℤ) (hk : k < 0 ∨ (n:ℤ) < k) : cellMean g d k u = 0 := by
  apply integral_eq_zero_of_ae
  have hphase : ∀ᵐ v ∂phaseMeasure, v ∈ Ioo (0:ℝ) 1 := by
    change ∀ᵐ v ∂volume.restrict (Icc (0:ℝ) 1), v ∈ Ioo 0 1
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume)).symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hphase] with v hv
  by_contra hn
  have H := hg hn
  rcases hk with h | h
  · have h' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    exact (not_lt_of_ge H.1) (mul_neg_of_pos_of_neg hd (by linarith [hv.2,hu.1]))
  · have h' : (n:ℝ)+1 ≤ k := by exact_mod_cast (show (n:ℤ)+1 ≤ k by omega)
    have hp := mul_pos hd (show (0:ℝ) < k+v-u-n by linarith [hv.1,hu.2])
    linarith [H.2]

private theorem regroup (n i : ℕ) (hi : i ≤ n) (μ : ℕ → ℝ) (G : ℤ → ℝ)
    (hG : ∀ k, k < 0 ∨ (n:ℤ) < k → G k = 0) :
    (∑ j ∈ Finset.range (2*n+1), μ j * G ((i:ℤ)+j-n)) =
      ∑ k ∈ Finset.range (n+1), μ (n+k-i)*G k := by
  let a := n-i
  have he : (∑ j ∈ Finset.range (2*n+1), μ j * G ((i:ℤ)+j-n)) =
      ∑ j ∈ Finset.Ico a (a+(n+1)), μ j * G ((i:ℤ)+j-n) := by
    symm; apply Finset.sum_subset
    · intro j hj; simp only [Finset.mem_Ico] at hj; apply Finset.mem_range.mpr; dsimp [a] at hj; omega
    · intro j _ hj; simp only [Finset.mem_Ico] at hj; dsimp [a] at hj
      rw [hG _ (by omega),mul_zero]
  rw [he,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl; intro k _
  congr 2 <;> dsimp [a] <;> omega

theorem weighted_grid_identity {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hi : Integrable f) (n : ℕ) {d : ℝ}
    (hd : 0 < d) (hsize : (n:ℝ)*d=2) (μ : ℕ → ℝ) :
    lagMixture n μ f d = d * ∫ u, gridMixture n μ f d u ∂phaseMeasure := by
  let g := otherColor f
  have hg : Measurable g := (measurable_const.sub hf).indicator measurableSet_Icc
  have gh : Function.support g ⊆ Icc 0 2 := support_indicator_subset ..
  have h1 (x) : ‖f x‖ ≤ 1 := (abs_of_nonneg (hb x).1).le.trans (hb x).2
  have h2 (x) : ‖g x‖ ≤ 1 := (abs_of_nonneg (other_range hb x).1).le.trans (other_range hb x).2
  have hI (i k : ℝ) : Integrable (fun u => cellMean f d i u * cellMean g d k u) phaseMeasure := by
    apply (integrable_const 1).mono' ((measurable_cellMean hf ..).mul (measurable_cellMean hg ..)).aestronglyMeasurable
    filter_upwards with u; change ‖cellMean f d i u * cellMean g d k u‖ ≤ 1; rw [norm_mul]; simpa using mul_le_mul (norm_cellMean_le h1 d i u) (norm_cellMean_le h2 d k u) (norm_nonneg _) zero_le_one
  let A (j i : ℕ) (u : ℝ) := μ j * (cellMean f d i u * cellMean g d (i+(j-n)) u)
  have hA (j i : ℕ) : Integrable (A j i) phaseMeasure := (hI ..).const_mul _
  have row (j : ℕ) : μ j * smoothLag (correlation f) d (j-n) =
      d * ∑ i ∈ Finset.range (n+1), ∫ u, A j i u ∂phaseMeasure := by
    rw [show smoothLag (correlation f) d (j-n) = _ from grid_correlation n hd (j-n) f g hf hg hi (hsize ▸ hs) h1 h2]
    simp [A,integral_const_mul,← Finset.mul_sum]; ring
  unfold lagMixture
  simp_rw [row,← Finset.mul_sum]
  congr 1
  simp_rw [← integral_finsetSum _ (fun i _ => hA _ i)]
  rw [← integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hA j i))]
  apply integral_congr_ae; filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
  rw [Finset.sum_comm,gridMixture]; apply Finset.sum_congr rfl; intro i hmem
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hmem)
  have r := regroup n i hi' μ (fun k => cellMean g d k u) (cell_offboard gh hd hsize hu)
  push_cast at r
  have HE (j : ℕ) : (i:ℝ)+(j-n) = i+j-n := by ring
  dsimp only [A]; simp_rw [HE,show ∀ j : ℕ, μ j * (cellMean f d i u * cellMean g d ((i:ℝ)+j-n) u) =
      cellMean f d i u * (μ j * cellMean g d ((i:ℝ)+j-n) u) by intro; ring,← Finset.mul_sum,r]
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; dsimp [g]; ring

end
end MinimumOverlap
