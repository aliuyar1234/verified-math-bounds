import MinimumOverlap.LeafBounds

open MeasureTheory ProbabilityTheory Set
namespace MinimumOverlap.Certificate.Forms
noncomputable section

def Model.penalty (m : Model) (q : ℚ) : ℚ := ((List.range (m.n+1)).map fun i =>
  max 0 (q-((m.diagonal[i]?.getD 0:ℤ):ℚ))*(if i=0 ∨ i=m.n then (1:ℚ)/3 else 1)).sum

private theorem capacity_mean {n : ℕ} (hn : 0<n) (i : ℕ) :
    (∫ u, capacity n i u ^2 ∂phaseMeasure) = if i=0 ∨ i=n then (1:ℝ)/3 else 1 := by
  have H (g : ℝ → ℝ) : (∫ u,g u ∂phaseMeasure) = ∫ u in (0:ℝ)..1, g u := by
    change (∫ u in Icc (0:ℝ) 1,g u) = _
    rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]
  by_cases z : i=0
  · simp only [capacity,z,ite_true,true_or]; rw [H,intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^2),integral_pow]; norm_num
  · by_cases e : i=n
    · norm_num [capacity,e,hn.ne',H,integral_pow]
    · simp [capacity,z,e]

private theorem penalty_step (w q a b : ℝ) (hb : 0≤b) (ba : b≤a) : q*(a-b)-max 0 (q-w)*a ≤ w*(a-b) := by
  rcases le_total q w with p|p
  · rw [max_eq_left (by linarith : q-w≤0)]; nlinarith only [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr ba)]
  · rw [max_eq_right (by linarith : 0≤q-w)]; nlinarith only [mul_nonneg (sub_nonneg.mpr p) hb]

theorem diagonal_threshold (m : Model) (q : ℚ) (hn : 0<m.n) {d : ℝ} (hd : 0<d) (hsize : (m.n:ℝ)*d=2)
    {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1) :
    2*m.n*(q:ℝ)*smoothLag (correlation f) d 0 - m.penalty q ≤ ∫ u, m.diagSlack f d u ∂phaseMeasure := by
  have fi : Integrable f := by by_contra h; rw [integral_undef h] at hm; norm_num at hm
  obtain ⟨_,_,spinB,_⟩ := spin_properties hf hs hb hm
  have zB (i u : ℝ) : ‖cellSpin f d i u‖ ≤ 1 := by rw [cellSpin_eq_mean hf hb]; exact norm_cellMean_le spinB d i u
  have zm (i : ℝ) : Measurable (cellSpin f d i) := (measurable_cellMean hf ..).sub (measurable_cellMean ((measurable_const.sub hf).indicator measurableSet_Icc) ..)
  have z2 (i : ℝ) : MemLp (cellSpin f d i) 2 phaseMeasure :=
    (memLp_top_of_bound (zm i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (zB i))).mono_exponent (by simp)
  have c2 (i : ℕ) : Integrable (fun u => capacity m.n i u ^2) phaseMeasure := by
    unfold capacity; split_ifs
    · exact ((continuous_const.sub continuous_id).pow 2).continuousOn.integrableOn_Icc
    · exact (continuous_id.pow 2).continuousOn.integrableOn_Icc
    · exact integrable_const _
  let a (i : ℕ) := ∫ u, capacity m.n i u^2 ∂phaseMeasure
  let b (i : ℕ) := ∫ u, cellSpin f d i u^2 ∂phaseMeasure
  let w (i : ℕ) : ℝ := m.diagonal[i]?.getD 0
  have bound (i : ℕ) (hi : i ∈ Finset.range (m.n+1)) :
      (q:ℝ)*(a i-b i)-max 0 ((q:ℝ)-w i)*a i ≤ w i*(a i-b i) := by
    apply penalty_step _ _ _ _ (integral_nonneg (fun _ => sq_nonneg _))
    apply integral_mono_ae (z2 i).integrable_sq (c2 i)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
    have H := cellSpin_bound hf hs hb d i u
    rw [board_mean hn hd hsize hu (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at H
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) H 2)
  have source : (∫ u,m.diagSlack f d u ∂phaseMeasure) = ∑ i ∈ Finset.range (m.n+1), w i*(a i-b i) := by
    unfold Model.diagSlack
    have J := integral_finsetSum Finset.univ (fun (i : Fin (m.n+1)) _ => ((c2 i).sub (z2 i).integrable_sq).const_mul (w i))
    simp only [Pi.sub_apply] at J
    rw [J,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => w i*(a i-b i))]
    apply Finset.sum_congr rfl; intro i _; rw [integral_const_mul,integral_sub (c2 i) (z2 i).integrable_sq]
  have pen : (m.penalty q:ℝ) = ∑ i ∈ Finset.range (m.n+1), max 0 ((q:ℝ)-w i)*a i := by
    unfold Model.penalty
    rw [Rat.cast_list_sum,List.map_map,← List.sum_toFinset _ List.nodup_range,
      show (List.range (m.n+1)).toFinset = Finset.range (m.n+1) by ext; simp]
    apply Finset.sum_congr rfl; intro i _
    dsimp [a,w]; rw [capacity_mean hn]; split_ifs <;> push_cast <;> ring
  have H := Finset.sum_le_sum bound
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum,← pen] at H
  have A : (∑ i ∈ Finset.range (m.n+1), a i)=(m.n:ℝ)-1/3 := capacity_energy hn
  have B : (∑ i ∈ Finset.range (m.n+1), b i)=(m.n:ℝ)-1/3-2*m.n*smoothLag (correlation f) d 0 := grid_spin_energy hf fi hs hb hn hd hsize
  rw [A,B] at H; rw [source]; simp only [mul_sub,Finset.sum_sub_distrib]; nlinarith only [H]

theorem endpoint_lower (A B C l x r P : ℝ) (ha : 0≤A) (hl : l≤x) (hr : x≤r)
    (pl : P ≤ C-A*l^2+B*l) (pr : P ≤ C-A*r^2+B*r) : P ≤ C-A*x^2+B*x := by
  by_cases hx : 2*A*x ≤ B
  · have H := mul_nonneg (sub_nonneg.mpr hl) (show 0≤B-A*(l+x) by nlinarith [mul_nonneg ha (sub_nonneg.mpr hl)])
    nlinarith
  · have H := mul_nonneg (sub_nonneg.mpr hr) (show 0≤A*(r+x)-B by nlinarith [mul_nonneg ha (sub_nonneg.mpr hr)])
    nlinarith

end
end MinimumOverlap.Certificate.Forms
