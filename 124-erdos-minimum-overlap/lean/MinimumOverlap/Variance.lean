import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

private def occupationWeight (l h x : ℝ) := (x-l)*(h-x)
private def occupationPrimitive (l h x : ℝ) :=
  (-1/3:ℝ)*(x*x*x) + ((h+l)/2)*(x*x) - (l*h)*x

private theorem occupation_deriv (l h x : ℝ) :
    HasDerivAt (occupationPrimitive l h) (occupationWeight l h x) x := by
  have H := hasDerivAt_id x
  convert ((((H.mul H).mul H).const_mul (-1/3:ℝ)).add ((H.mul H).const_mul ((h+l)/2))).sub
    (H.const_mul (l*h)) using 1
  · funext y; rfl
  · dsimp [occupationWeight]; ring

private theorem weighted_displacement {H : ℝ → ℝ} {a b l h s t : ℝ} (hst : s ≤ t)
    (hc : AbsolutelyContinuousOnInterval H s t)
    (hr : ∀ x ∈ Icc s t, l ≤ H x ∧ H x ≤ h)
    (hd : ∀ᵐ x, x ∈ Icc s t → -a ≤ deriv H x ∧ deriv H x ≤ b) :
    let I := (∫ x in s..t, occupationWeight l h (H x))
    let P := occupationPrimitive l h;
    -a * I ≤ P (H t) - P (H s) ∧ P (H t) - P (H s) ≤ b * I := by
  dsimp only
  let w := fun x => occupationWeight l h (H x)
  have iac : AbsolutelyContinuousOnInterval (fun x => occupationPrimitive l h (H x)) s t :=
    ((((hc.fun_mul hc).fun_mul hc).const_mul (-1/3:ℝ)).fun_add ((hc.fun_mul hc).const_mul ((h+l)/2))).fun_sub (hc.const_mul (l*h))
  have wi : ContinuousOn w (uIcc s t) :=
    (hc.continuousOn.sub continuousOn_const).mul (continuousOn_const.sub hc.continuousOn)
  have integ := hc.intervalIntegrable_deriv.mul_continuousOn wi
  have ident : (∫ x in s..t, deriv H x * w x) = occupationPrimitive l h (H t) - occupationPrimitive l h (H s) := by
    rw [← iac.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hc.ae_differentiableAt] with x hx hmem
    have H' := (occupation_deriv l h (H x)).comp x (hx (uIoc_subset_uIcc hmem)).hasDerivAt
    simpa [w,mul_comm,Function.comp_def] using H'.deriv.symm
  rw [← ident]
  change -a * (∫ x in s..t, w x) ≤ _ ∧ _ ≤ b * (∫ x in s..t, w x)
  simp_rw [← intervalIntegral.integral_const_mul]
  have hboth : ∀ᵐ x ∂volume.restrict (Icc s t),
      -a*w x ≤ deriv H x*w x ∧ deriv H x*w x ≤ b*w x := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hd] with x hx ht
    have hw : 0 ≤ w x := mul_nonneg (sub_nonneg.mpr (hr x ht).1) (sub_nonneg.mpr (hr x ht).2)
    exact ⟨mul_le_mul_of_nonneg_right (hx ht).1 hw,mul_le_mul_of_nonneg_right (hx ht).2 hw⟩
  exact ⟨intervalIntegral.integral_mono_ae_restrict hst (wi.intervalIntegrable.const_mul _) integ (hboth.mono fun _ => And.left),
    intervalIntegral.integral_mono_ae_restrict hst integ (wi.intervalIntegrable.const_mul _) (hboth.mono fun _ => And.right)⟩

/-- A closed absolutely continuous path with slopes between `-a` and `b` has
variance at most `(ab/(a+b))²/12` under uniform sampling of its parameter. -/
theorem periodic_variance {H : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b)
    (hc : AbsolutelyContinuousOnInterval H 0 1) (hclose : H 0 = H 1)
    (hd : ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → -a ≤ deriv H x ∧ deriv H x ≤ b) :
    12 * ((∫ t in (0:ℝ)..1, (H t)^2) - (∫ t in (0:ℝ)..1, H t)^2) ≤ (a*b/(a+b))^2 := by
  have hcon : ContinuousOn H (Icc 0 1) := by simpa [uIcc_of_le zero_le_one] using hc.continuousOn
  obtain ⟨u,hu,hlo⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hcon
  obtain ⟨v,hv,hhi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcon
  let l := H u
  let h := H v
  let R := h-l
  let r := a*b/(a+b)
  have hR : 0 ≤ R := sub_nonneg.mpr (hlo hv)
  let W := fun x => occupationWeight l h (H x)
  let P := fun x => occupationPrimitive l h (H x)
  let I := ∫ t in (0:ℝ)..1, W t
  have bound (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      -a*(∫ x in s..t, W x) ≤ P t-P s ∧ P t-P s ≤ b*(∫ x in s..t, W x) := by
    have hsub : Icc s t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hs ht
    apply weighted_displacement hst (hc.mono (by simpa [uIcc_of_le hst,uIcc_of_le zero_le_one] using hsub))
      (fun x hx => ⟨hlo (hsub hx),hhi (hsub hx)⟩)
    filter_upwards [hd] with x hx hxt; exact hx (hsub hxt)
  have wcon : ContinuousOn W (Icc 0 1) :=
    (hcon.sub continuousOn_const).mul (continuousOn_const.sub hcon)
  have wi (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : IntervalIntegrable W volume s t :=
    (wcon.mono (show uIcc s t ⊆ Icc 0 1 by rw [uIcc_of_le hst]; exact Icc_subset_Icc hs ht)).intervalIntegrable
  have wi0 := wi 0 1 le_rfl zero_le_one le_rfl
  have add3 (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      (∫ x in 0..s, W x) + (∫ x in s..t, W x) + (∫ x in t..1, W x) = I := by
    rw [intervalIntegral.integral_add_adjacent_intervals (wi 0 s le_rfl hs (hst.trans ht)) (wi s t hs hst ht),
      intervalIntegral.integral_add_adjacent_intervals (wi 0 t le_rfl (hs.trans hst) ht) (wi t 1 (hs.trans hst) ht le_rfl)]
  have pc : P 0 = P 1 := congrArg (occupationPrimitive l h) hclose
  have pay : (a+b)*(P v-P u) ≤ a*b*I := by
    rcases le_total u v with huv | hvu
    · have h1 := (bound 0 u le_rfl hu.1 hu.2).1
      have h2 := (bound u v hu.1 huv hv.2).2
      have h3 := (bound v 1 hv.1 hv.2 le_rfl).1
      rw [← add3 u v hu.1 huv hv.2]
      rw [← pc] at h3
      nlinarith only [mul_le_mul_of_nonneg_left h2 ha,mul_le_mul_of_nonneg_left (add_le_add h1 h3) hb]
    · have h1 := (bound 0 v le_rfl hv.1 hv.2).2
      have h2 := (bound v u hv.1 hvu hu.2).1
      have h3 := (bound u 1 hu.1 hu.2 le_rfl).2
      rw [← add3 v u hv.1 hvu hu.2]
      rw [← pc] at h3
      nlinarith only [mul_le_mul_of_nonneg_left h2 hb,mul_le_mul_of_nonneg_left (add_le_add h1 h3) ha]
  have pd : P v-P u = R^3/6 := by dsimp [P,occupationPrimitive,R,h,l]; ring
  have hocc : R^3 ≤ 6*r*I := by
    rw [pd] at pay
    have hmul : r*(a+b) = a*b := by dsimp [r]; field_simp
    apply le_of_mul_le_mul_right (a := a+b) _ hab
    nlinarith only [pay,congrArg (· * I) hmul]
  let m := ∫ x in (0:ℝ)..1, H x
  let V := (∫ x in (0:ℝ)..1, H x^2) - m^2
  have hH := hc.continuousOn.intervalIntegrable (μ := volume)
  have hH2 : IntervalIntegrable (fun x => H x^2) volume 0 1 := (hc.continuousOn.pow 2).intervalIntegrable
  have iw : I = (l+h)*m - (∫ x in (0:ℝ)..1, H x^2) - l*h := by
    have he (x : ℝ) : W x = ((l+h)*H x - H x^2) - l*h := by dsimp [W,occupationWeight]; ring
    simp only [I,he]
    have hdiff : IntervalIntegrable (fun x => (l+h)*H x - H x^2) volume 0 1 := (hH.const_mul _).sub hH2
    rw [intervalIntegral.integral_sub hdiff (intervalIntegrable_const (c := l*h)),
      intervalIntegral.integral_sub (hH.const_mul _) hH2,intervalIntegral.integral_const_mul]
    simp [m]
  have hvb : 4*V ≤ R^2 - 4*I := by
    dsimp [V,R]; rw [iw]; nlinarith only [sq_nonneg (2*m-l-h)]
  have hr : 0 ≤ r := div_nonneg (mul_nonneg ha hb) hab.le
  change 12*V ≤ r^2
  obtain hr | hr := hr.eq_or_lt
  · have R0 : R=0 := by
      rw [← hr] at hocc
      by_contra hn
      have hp := pow_pos (lt_of_le_of_ne hR (Ne.symm hn)) 3
      linarith
    have I0 : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one (fun x hx =>
      mul_nonneg (sub_nonneg.mpr (hlo hx)) (sub_nonneg.mpr (hhi hx)))
    rw [R0] at hvb
    rw [← hr]; linarith
  · apply le_of_mul_le_mul_right (a := r) _ hr
    nlinarith only [mul_le_mul_of_nonneg_left hvb hr.le,hocc,
      mul_nonneg (sq_nonneg (R-r)) (show 0 ≤ 2*R+r by linarith)]

end
end MinimumOverlap
