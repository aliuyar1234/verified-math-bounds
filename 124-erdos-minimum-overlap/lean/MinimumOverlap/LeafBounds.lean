import MinimumOverlap.LeafExpectation

open MeasureTheory ProbabilityTheory Set
namespace MinimumOverlap.Certificate.Forms
noncomputable section

def Model.capSum (m : Model) : ℤ := ((List.range (2*m.n+1)).map fun j =>
  max 0 (m.lag[j]?.getD 0) * (if j=0 ∨ j=2*m.n then 1 else 2)).sum

def Model.floorPoly (m : Model) (h : ℚ) : ℚ :=
  (m.phase0:ℚ)+m.phase2/12-m.n*m.energy-m.square*m.n^4*h^2+m.linear*m.n^2*h

def Model.outerCheck (m : Model) (l r t : ℚ) : Bool :=
  decide (0<m.n ∧ 0<m.capSum ∧ 0≤m.square ∧ m.square*m.n ≤ 3*m.energy ∧ 0≤m.trace) &&
  m.diagonal.all (fun z => 0≤z) &&
  decide (4*m.n*(m.capSum:ℚ)*t ≤ m.floorPoly l ∧ 4*m.n*(m.capSum:ℚ)*t ≤ m.floorPoly r)

theorem mixture_cap (m : Model) {d : ℝ} (hd : 0<d) (hsize : (m.n:ℝ)*d=2)
    {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {M : ℝ} (cap : ∀ t, correlation f t ≤ M) :
    (16/d)*lagMixture m.n m.weights f d ≤ (4*m.n*m.capSum)*M := by
  obtain ⟨H,Hplus,Hminus⟩ := smoothed_caps hf hs hb cap hd hsize
  have H0 : ∀ j ∈ Finset.range (2*m.n+1), m.weights j * smoothLag (correlation f) d (j-m.n) ≤
      ((max 0 (m.lag[j]?.getD 0):ℤ):ℝ)*(if j=0 ∨ j=2*m.n then 1 else 2)*M/2 := by
    intro j _
    have c := H ((j:ℝ)-m.n)
    have h' : smoothLag (correlation f) d (j-m.n) ≤ (if j=0 ∨ j=2*m.n then 1 else 2)*M/2 := by
      split
      · rename_i h; rcases h with rfl|rfl
        · simpa using Hminus
        · push_cast; simp only [one_mul]; convert Hplus using 2; ring
      · linarith only [c.2]
    have w0 : (0:ℝ) ≤ ((max 0 (m.lag[j]?.getD 0):ℤ):ℝ) := by exact_mod_cast le_max_left 0 _
    have w1 : m.weights j ≤ ((max 0 (m.lag[j]?.getD 0):ℤ):ℝ) := by unfold Model.weights; exact_mod_cast le_max_right 0 _
    exact (mul_le_mul w1 h' c.1 w0).trans_eq (by ring)
  have he : (m.capSum:ℝ) = ∑ j ∈ Finset.range (2*m.n+1), ((max 0 (m.lag[j]?.getD 0):ℤ):ℝ)*(if j=0 ∨ j=2*m.n then 1 else 2) := by
    unfold Model.capSum; rw [Int.cast_list_sum,List.map_map,← List.sum_toFinset _ List.nodup_range]
    rw [show (List.range (2*m.n+1)).toFinset = Finset.range (2*m.n+1) by ext; simp]
    simp [apply_ite]
  have h := Finset.sum_le_sum H0
  simp only [← Finset.sum_div,← Finset.sum_mul,← he] at h
  have final := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤16/d by positivity)
  change 16/d*lagMixture m.n m.weights f d ≤ _ at final
  apply final.trans_eq
  field_simp; nlinarith only [congrArg (fun x : ℝ => x*m.capSum*M) hsize]

private theorem concave_min (A B l x r : ℝ) (ha : 0≤A) (hl : l≤x) (hr : x≤r) :
    min (-A*l^2+B*l) (-A*r^2+B*r) ≤ -A*x^2+B*x := by
  by_cases hx : 2*A*x ≤ B
  · apply (min_le_left _ _).trans
    have H := mul_nonneg (sub_nonneg.mpr hl) (show 0≤B-A*(l+x) by nlinarith [mul_nonneg ha (sub_nonneg.mpr hl)])
    nlinarith
  · apply (min_le_right _ _).trans
    have H := mul_nonneg (sub_nonneg.mpr hr) (show 0≤A*(r+x)-B by nlinarith [mul_nonneg ha (sub_nonneg.mpr hr)])
    nlinarith

theorem outer_model_bound (m : Model) (l r t : ℚ) (hc : m.outerCheck l r t = true)
    (ps : ∀ x : ℕ → ℝ, 0 ≤ value m.remainder x) {f : ℝ → ℝ} (hf : Measurable f)
    (hs : Function.support f ⊆ Icc 0 2) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1)
    (hl : (l:ℝ)≤firstMoment f) (hr : firstMoment f≤r) (M : ℝ) (cap : ∀ z, correlation f z≤M) : (t:ℝ)≤M := by
  simp only [Model.outerCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hn,hcpos,hsq,he,htrace⟩,hdiag⟩,pl,pr⟩ := hc
  let d : ℝ := 2/m.n
  have np : (0:ℝ)<m.n := by exact_mod_cast hn
  have hd : 0<d := by dsimp [d]; positivity
  have sz : (m.n:ℝ)*d=2 := by dsimp [d]; field_simp
  have bound := model_expectation m hn hd sz hf hs hb hm ps
  have cap' := mixture_cap m hd sz hf hs hb cap
  let A : ℝ := (m.square:ℝ)*m.n^4
  let B : ℝ := (m.linear:ℝ)*m.n^2
  let C : ℝ := (m.phase0:ℝ)+m.phase2/12-m.n*m.energy
  have sq : (0:ℝ) ≤ m.square := by exact_mod_cast hsq
  have he' : (m.square:ℝ)*m.n ≤ 3*m.energy := by exact_mod_cast he
  have hE : A/(3*m.n^2) ≤ (m.n:ℝ)*m.energy := by
    apply (div_le_iff₀ (by positivity)).mpr; dsimp [A]
    nlinarith only [mul_le_mul_of_nonneg_right he' (show (0:ℝ) ≤ m.n^3 by positivity)]
  let z := deficit f m.n d
  have ⟨z0,z1⟩ := deficit_unit hf hs hb hn hd sz
  have V := gridMoment_variance hf hs hb hm hn hd sz
  have eqE : (∫ u, wrappedEnergy f m.n d u ∂phaseMeasure) = m.n*(1-z) := by dsimp [z,deficit]; field_simp; ring
  have A0 : 0≤A := by dsimp [A]; positivity
  have hVar : A*variance (gridMoment m.n d f) phaseMeasure ≤ (m.n:ℝ)*m.energy*z := by
    apply (mul_le_mul_of_nonneg_left V A0).trans
    calc
      _ = A/(3*m.n^2)*z^2 := by dsimp [z]; ring
      _ ≤ A/(3*m.n^2)*z := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg z0 (sub_nonneg.mpr z1)] : z^2≤z) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hE z0
  have diag0 : 0 ≤ ∫ u, m.diagSlack f d u ∂phaseMeasure := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
    apply Finset.sum_nonneg; intro i _
    have hbnd := cellSpin_bound hf hs hb d i u
    rw [board_mean hn hd sz hu (Nat.le_of_lt_succ i.isLt)] at hbnd
    have pos : 0≤m.diagonal[i.val]?.getD 0 := by
      cases h : m.diagonal[i.val]? with
      | none => simp
      | some v =>
        obtain ⟨hi, hv⟩ := Array.getElem?_eq_some_iff.mp h
        simpa [hv] using of_decide_eq_true (Array.all_eq_true.mp hdiag i.val hi)
    refine mul_nonneg (by exact_mod_cast pos) (sub_nonneg.mpr ?_)
    rw [← sq_abs (cellSpin f d i u)]
    exact pow_le_pow_left₀ (abs_nonneg _) hbnd 2
  have tr0 : 0≤(m.n:ℝ)-1/3-2*m.n*smoothLag (correlation f) d 0 := by
    have fi : Integrable f := by by_contra h; rw [integral_undef h] at hm; norm_num at hm
    rw [← grid_spin_energy hf fi hs hb hn hd sz]; exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have ext (x : ℚ) (p : 4*m.n*(m.capSum:ℚ)*t ≤ m.floorPoly x) :
      4*m.n*(m.capSum:ℝ)*t ≤ C+(-A*x^2+B*x) := by
    have pc : (((4*m.n*(m.capSum:ℚ)*t:ℚ):ℝ)) ≤ ((m.floorPoly x:ℚ):ℝ) := by exact_mod_cast p
    unfold Model.floorPoly at pc; push_cast at pc
    dsimp [C,A,B]; linarith only [pc]
  have p := concave_min A B l (firstMoment f) r A0 hl hr
  have both : 4*m.n*(m.capSum:ℝ)*t ≤ C+min (-A*l^2+B*l) (-A*r^2+B*r) := by rw [min_def]; split <;> first | exact ext l pl | exact ext r pr
  rw [eqE] at bound
  change _ ≤ (16/d)*lagMixture m.n m.weights f d at bound
  have hp : (0:ℝ) < m.capSum := by exact_mod_cast hcpos
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<4*m.n*m.capSum by positivity)).mp
  dsimp only [A,B,C] at hVar p both
  have trace_pos := mul_nonneg (show (0:ℝ)≤m.trace by exact_mod_cast htrace) tr0
  nlinarith only [bound,cap',hVar,p,both,trace_pos,diag0]

end
end MinimumOverlap.Certificate.Forms
