import MinimumOverlap.LagPayment

open MeasureTheory ProbabilityTheory Set
namespace MinimumOverlap.Certificate.Forms
noncomputable section

def paidCheck (m : Model) (xs : Payments) (q l r t : ℚ) : Bool :=
  decide (0<m.n ∧ 0<priceCost m xs ∧ 0≤m.square ∧ m.square*m.n ≤ 3*m.energy ∧ 0≤m.trace ∧ priceSlope m xs≤q) &&
  xs.all (fun a => decide (0<a.1 ∧ a.1≤m.n ∧ 0≤a.2)) &&
  decide (8*m.n*priceCost m xs*t ≤ m.floorPoly l - 4*m.penalty q ∧ 8*m.n*priceCost m xs*t ≤ m.floorPoly r - 4*m.penalty q)

theorem paid_bound (m : Model) (xs : Payments) (q l r t : ℚ) (ok : paidCheck m xs q l r t=true)
    (ps : ∀ x : ℕ → ℝ, 0 ≤ value m.remainder x) {f : ℝ → ℝ} (hf : Measurable f)
    (hs : Function.support f ⊆ Icc 0 2) (hb : ∀ x, 0≤f x ∧ f x≤1) (hm : (∫ x, f x)=1)
    (hl : (l:ℝ)≤firstMoment f) (hr : firstMoment f≤r) (M : ℝ) (cap : ∀ z, correlation f z≤M) : (t:ℝ)≤M := by
  simp only [paidCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨hn,c0,asq,en,tr,sl⟩,xsok⟩,pl,pr⟩ := ok
  let d : ℝ := 2/m.n
  have np : (0:ℝ)<m.n := by exact_mod_cast hn
  have hd : 0<d := by dsimp [d]; positivity
  have size : (m.n:ℝ)*d=2 := by dsimp [d]; field_simp
  have bound := model_expectation m hn hd size hf hs hb hm ps
  have pay := lag_payment m xs xsok hd size hf hs hb hm cap
  have diag := diagonal_threshold m q hn hd size hf hs hb hm
  let A : ℝ := (m.square:ℝ)*m.n^4
  let B : ℝ := (m.linear:ℝ)*m.n^2
  let C : ℝ := (m.phase0:ℝ)+m.phase2/12-m.n*m.energy-4*(m.penalty q:ℝ)
  let z := deficit f m.n d
  have a0 : (0:ℝ)≤m.square := by exact_mod_cast asq
  have A0 : 0≤A := by dsimp [A]; positivity
  have en' : (m.square:ℝ)*m.n≤3*m.energy := by exact_mod_cast en
  have hbess : A/(3*m.n^2) ≤ (m.n:ℝ)*m.energy := by
    apply (div_le_iff₀ (by positivity)).mpr; dsimp [A]
    nlinarith only [mul_le_mul_of_nonneg_right en' (show (0:ℝ)≤m.n^3 by positivity)]
  have ⟨z0,z1⟩ := deficit_unit hf hs hb hn hd size
  have V := gridMoment_variance hf hs hb hm hn hd size
  have eqE : (∫ u,wrappedEnergy f m.n d u ∂phaseMeasure) = m.n*(1-z) := by dsimp [z,deficit]; field_simp; ring
  have var : A*variance (gridMoment m.n d f) phaseMeasure ≤ (m.n:ℝ)*m.energy*z := by
    apply (mul_le_mul_of_nonneg_left V A0).trans
    calc
      _ = A/(3*m.n^2)*z^2 := by dsimp [z]; ring
      _ ≤ A/(3*m.n^2)*z := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg z0 (sub_nonneg.mpr z1)] : z^2≤z) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hbess z0
  have edge (v : ℚ) (h : 8*m.n*priceCost m xs*t ≤ m.floorPoly v-4*m.penalty q) :
      8*m.n*(priceCost m xs:ℝ)*t ≤ C-A*(v:ℝ)^2+B*v := by
    have H : ((8*m.n*priceCost m xs*t:ℚ):ℝ) ≤ ((m.floorPoly v-4*m.penalty q:ℚ):ℝ) := by exact_mod_cast h
    unfold Model.floorPoly at H; push_cast at H; dsimp [C,A,B]; linarith only [H]
  have floor := endpoint_lower A B C l (firstMoment f) r _ A0 hl hr (edge l pl) (edge r pr)
  have tr0 : 0≤(m.n:ℝ)-1/3-2*m.n*smoothLag (correlation f) d 0 := by
    have fi : Integrable f := by by_contra h; rw [integral_undef h] at hm; norm_num at hm
    rw [← grid_spin_energy hf fi hs hb hn hd size]; exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have s0 := ((smoothed_caps hf hs hb cap hd size).1 0).1
  have hsl : (priceSlope m xs:ℝ) ≤ q := by exact_mod_cast sl
  have trpos := mul_nonneg (show (0:ℝ)≤m.trace by exact_mod_cast tr) tr0
  have slope := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsl s0) (show (0:ℝ)≤8*m.n by positivity)
  have upper := mul_le_mul_of_nonneg_left pay (show (0:ℝ)≤8*m.n by positivity)
  have factor : 16/d=8*m.n := by dsimp [d]; field_simp; norm_num
  rw [factor,eqE] at bound
  have cp : (0:ℝ)<priceCost m xs := by exact_mod_cast c0
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<8*m.n*priceCost m xs by positivity)).mp
  dsimp only [A,B,C] at var floor
  nlinarith only [bound,upper,slope,floor,diag,var,trpos]

end
end MinimumOverlap.Certificate.Forms
