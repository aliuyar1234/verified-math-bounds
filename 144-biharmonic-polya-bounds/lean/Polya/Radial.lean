import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

open MeasureTheory Set intervalIntegral

namespace Polya

/-- The supporting line of the convex reciprocal square at the midpoint. -/
theorem reciprocal_square_tangent {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    (3*h - 2*t)/h^3 ≤ 1/t^2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (t-h)) (show 0 ≤ 2*t+h by positivity)]

private noncomputable def gain (p a t : ℝ) :=
  p * (a-t)*(t-1)*(3*((a+1)/2)-2*t)/((a+1)/2)^3

private theorem gain_integral {p a : ℝ} (ha : 1 < a) :
    (∫ t in (1:ℝ)..a, gain p a t) = p*(a-1)^3/(6*((a+1)/2)^2) := by
  let h := (a+1)/2
  have hh : 0 < h := by dsimp [h]; linarith
  let F := fun t : ℝ => p / h^3 *
    (t^4/2 - (3*h+2*(a+1))*t^3/3 + (3*h*(a+1)+2*a)*t^2/2 - 3*h*a*t)
  have he : (∫ t in (1:ℝ)..a, gain p a t) = F a - F 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      dsimp [F, gain, h]
      generalize ((a+1)/2) = m
      convert (((((hasDerivAt_pow 4 t).div_const 2).sub (((hasDerivAt_pow 3 t).const_mul
        (3*m+2*(a+1))).div_const 3)).add (((hasDerivAt_pow 2 t).const_mul
        (3*m*(a+1)+2*a)).div_const 2)).sub ((hasDerivAt_id t).const_mul (3*m*a))).const_mul
        (p/m^3) using 1
      all_goals norm_num
      all_goals ring
    · apply Continuous.intervalIntegrable
      unfold gain
      fun_prop
  rw [he]
  dsimp [F,h] at *
  field_simp
  ring

private noncomputable def cone (p a t : ℝ) := a*p*t^(p-1) - p*t^p

private theorem cone_integrable {p a x y : ℝ} (hp : 0 < p) :
    IntervalIntegrable (cone p a) volume x y :=
  ((intervalIntegrable_rpow' (by linarith : -1 < p-1)).const_mul _).sub
    ((intervalIntegrable_rpow' (by linarith : -1 < p)).const_mul _)

private theorem cone_value {p a t : ℝ} (ht : 0 < t) :
    cone p a t = (a-t)*(p*t^(p-1)) := by
  have H := Real.rpow_add_one ht.ne' (p-1)
  rw [sub_add_cancel] at H
  unfold cone
  rw [H]
  ring

private theorem cone_integral {p : ℝ} (hp : 0 < p) :
    let a := 1+1/p
    (∫ t in (0:ℝ)..a, cone p a t) = (a-1)*a^p := by
  intro a
  have ha : 0 < a := by dsimp [a]; positivity
  unfold cone
  rw [intervalIntegral.integral_sub
    ((intervalIntegrable_rpow' (by linarith : -1 < p-1)).const_mul _)
    ((intervalIntegrable_rpow' (by linarith : -1 < p)).const_mul _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
  rw [sub_add_cancel, Real.zero_rpow hp.ne',
    Real.zero_rpow (by linarith : p+1 ≠ 0), Real.rpow_add_one ha.ne']
  dsimp [a]
  field_simp
  ring

/-- Density g is measured against dt on the positive energy half-line. -/
theorem radial_mass_gain {p : ℝ} (hp : 0 < p) (g : ℝ → ℝ)
    (hi : IntegrableOn g (Ioi 0)) (hiE : IntegrableOn (fun t => t*g t) (Ioi 0))
    (hcap : ∀ t, 0 < t → 0 ≤ g t ∧ g t ≤ p*t^(p-1) ∧ t*g t ≤ p*t^(p-1))
    (hE : (∫ t in Ioi (0:ℝ), t*g t) ≤ ∫ t in Ioi (0:ℝ), g t) :
    let a := 1+1/p
    (∫ t in Ioi (0:ℝ), g t) ≤ a^p - 2/(3*p*(a+1)^2) := by
  intro a
  have ha : 1 < a := by dsimp [a]; linarith [one_div_pos.mpr hp]
  let F := fun t : ℝ => a*g t - t*g t
  have hF : IntegrableOn F (Ioi 0) := (hi.const_mul a).sub hiE
  have fi {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : IntervalIntegrable F volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2
      (hF.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx)))
  have Ftail : (∫ t in Ioi a, F t) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : a < t := ht
    dsimp [F]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) (hcap t (by linarith)).1]
  have split := integral_interval_add_Ioi hF (hF.mono_set (Ioi_subset_Ioi (by linarith : 0 ≤ a)))
  have full : (∫ t in Ioi (0:ℝ), F t) =
       a*(∫ t in Ioi (0:ℝ), g t) - ∫ t in Ioi (0:ℝ), t*g t := by
    unfold F
    rw [integral_sub (hi.const_mul a) hiE, MeasureTheory.integral_const_mul]
  have low : (∫ t in (0:ℝ)..1, F t) ≤ ∫ t in (0:ℝ)..1, cone p a t := by
    apply integral_mono_on_of_le_Ioo zero_le_one (fi le_rfl zero_le_one) (cone_integrable hp)
    intro t ht
    rw [cone_value ht.1]
    dsimp [F]
    nlinarith [mul_nonneg (show 0 ≤ a-t by linarith [ht.2]) (sub_nonneg.mpr (hcap t ht.1).2.1)]
  have gInt : IntervalIntegrable (gain p a) volume 1 a := by
    apply Continuous.intervalIntegrable
    unfold gain
    fun_prop
  have high : (∫ t in (1:ℝ)..a, F t) ≤ ∫ t in (1:ℝ)..a, cone p a t - gain p a t := by
    apply integral_mono_on_of_le_Ioo ha.le (fi zero_le_one ha.le) ((cone_integrable hp).sub gInt)
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h := hcap t ht0
    have hpwr := Real.one_le_rpow ht.1.le hp.le
    have hrel := Real.rpow_add_one ht0.ne' (p-1)
    rw [sub_add_cancel] at hrel
    have hgt : g t ≤ p*t^(p-1)/t := (le_div_iff₀ ht0).2 (by linarith [h.2.2])
    have hh : 0 < (a+1)/2 := by linarith
    have hline := reciprocal_square_tangent ht0 hh
    have gainle : gain p a t ≤ p*(a-t)*(t-1)*(1/t^2) := by
      unfold gain
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hline (by positivity [sub_nonneg.mpr ht.2.le, sub_nonneg.mpr ht.1.le])
    have hpwr' : 1/t^2 ≤ t^(p-1)/t := by
      rw [div_le_div_iff₀ (by positivity) ht0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hpwr) ht0.le]
    have gainle' := gainle.trans (mul_le_mul_of_nonneg_left hpwr'
      (show 0 ≤ p*(a-t)*(t-1) from mul_nonneg (mul_nonneg hp.le
        (sub_nonneg.mpr ht.2.le)) (sub_nonneg.mpr ht.1.le)))
    rw [cone_value ht0]
    dsimp [F]
    have tmp := mul_le_mul_of_nonneg_left hgt (sub_nonneg.mpr ht.2.le)
    have heq : (a-t)*(p*t^(p-1)/t) + p*(a-t)*(t-1)*(t^(p-1)/t)
        = (a-t)*(p*t^(p-1)) := by field_simp; ring
    linarith only [gainle', heq, show a*g t-t*g t ≤ (a-t)*(p*t^(p-1)/t) by linarith only [tmp, mul_sub a 0 (g t), sub_mul a t (g t)]]
  rw [intervalIntegral.integral_sub (cone_integrable hp) gInt, gain_integral ha] at high
  have Fjoin := integral_add_adjacent_intervals (fi le_rfl zero_le_one) (fi zero_le_one ha.le)
  have Cjoin := integral_add_adjacent_intervals (cone_integrable (a := a) (x := 0) (y := 1) hp)
    (cone_integrable (y := a) hp)
  rw [cone_integral hp] at Cjoin
  have haux : (a-1)*(∫ t in Ioi (0:ℝ), g t) ≤ (a-1)*a^p-p*(a-1)^3/(6*((a+1)/2)^2) := by
    linarith only [hE, full, split, Ftail, low, high, Fjoin, Cjoin,
      sub_mul a 1 (∫ t in Ioi (0:ℝ), g t), one_mul (∫ t in Ioi (0:ℝ), g t)]
  apply le_of_mul_le_mul_left (a := a-1) _ (by linarith)
  refine haux.trans_eq ?_
  have hden : a-1=1/p := by dsimp [a]; ring
  rw [mul_sub, hden]
  field_simp
  ring

theorem exp_one_lt_eleven_fourths : Real.exp 1 < 11/4 := by
  refine (Real.exp_bound' (x := 1) zero_le_one le_rfl (n := 4) (by decide)).trans_lt ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem negative_power_tangent {p u : ℝ} (hp : 0 < p) (hu : u < 1) :
    1+u/p ≤ (1-u)^(-(1/p)) := by
  have hx : 0 < 1-u := by linarith
  have hlog := Real.log_le_sub_one_of_pos hx
  have he := Real.add_one_le_exp (Real.log (1-u) * -(1/p))
  rw [Real.rpow_def_of_pos hx]
  calc
    _ ≤ Real.log (1-u) * -(1/p) + 1 := by
      have h := mul_le_mul_of_nonpos_right hlog (neg_nonpos.mpr (one_div_nonneg.mpr hp.le))
      linarith [show u/p = u*(1/p) by ring]
    _ ≤ _ := he

private theorem coefficient_of_mass {p M : ℝ} (hp : 0 < p) (hM : 0 < M)
    (h : M ≤ (1+1/p)^p - 2/(3*p*(1+1/p+1)^2)) :
    p/(p+1)*(1+8/(33*(2*p+1)^2)) ≤ M^(-(1/p)) := by
  let a := 1+1/p
  let A := a^p
  let u := 2/(3*p*(a+1)^2)/A
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := Real.rpow_pos_of_pos ha _
  have heu : A < 11/4 := by
    apply lt_of_le_of_lt _ exp_one_lt_eleven_fourths
    dsimp [A]
    rw [Real.rpow_def_of_pos ha]
    apply Real.exp_le_exp.mpr
    have hlog := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos ha) hp.le
    refine hlog.trans_eq ?_
    dsimp [a]; field_simp; ring
  have hmul : A*u = 2/(3*p*(a+1)^2) := by
    dsimp [u]; field_simp
  change M ≤ A - 2/(3*p*(a+1)^2) at h
  have hmass : M ≤ A*(1-u) := by rw [mul_sub, mul_one, hmul]; exact h
  have hu : u < 1 := by nlinarith [hmass, mul_nonneg hA.le (show 0 ≤ 0 by norm_num)]
  have hbase : A ^ (-(1/p)) = p/(p+1) := by
    dsimp [A]
    rw [← Real.rpow_mul ha.le, show p * -(1/p) = -1 by field_simp, Real.rpow_neg_one]
    dsimp [a]; field_simp
  have hgain : 8/(33*(2*p+1)^2) ≤ u/p := by
    dsimp [u,a]
    have hr : 0 < 2*p+1 := by positivity
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ 11-4*A by linarith) (sq_nonneg (2*p+1))]
  calc
    _ ≤ p/(p+1)*(1+u/p) := by gcongr
    _ ≤ A^(-(1/p))*(1-u)^(-(1/p)) := by
      rw [hbase]; gcongr; exact negative_power_tangent hp hu
    _ = (A*(1-u))^(-(1/p)) := (Real.mul_rpow hA.le (by linarith)).symm
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hM hmass (neg_nonpos.mpr (one_div_nonneg.mpr hp.le))

/-- t is the energy coordinate r^(2l), with radial volume element p*t^(p-1) dt. -/
theorem polyharmonic_closed_form_bound (n l : ℕ) (hn : 2 ≤ n) (hl : 2 ≤ l)
    (f : ℝ → ℝ) :
    let p : ℝ := n/(2*(l:ℝ))
    let g := fun t : ℝ => p*t^(p-1)*f t
    let M := ∫ t in Ioi (0:ℝ), g t
    IntegrableOn g (Ioi 0) → IntegrableOn (fun t => t*g t) (Ioi 0) →
    (∀ t, 0 < t → 0 ≤ f t ∧ f t ≤ min 1 (1/t)) →
    (∫ t in Ioi (0:ℝ), t*g t) ≤ M → 0 < M →
    p/(p+1)*(1+8/(33*(2*p+1)^2)) ≤ M^(-(1/p)) ∧
    (n:ℝ)/(n+2*(l:ℝ)) < p/(p+1)*(1+8/(33*(2*p+1)^2)) := by
  intro p g M hi hE hc henergy hM
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hp : 0 < p := by dsimp [p]; positivity
  constructor
  · apply coefficient_of_mass hp hM
    apply radial_mass_gain hp g hi hE _ henergy
    intro t ht
    obtain ⟨h0,h1⟩ := hc t ht
    have hw : 0 ≤ p*t^(p-1) := (mul_pos hp (Real.rpow_pos_of_pos ht _)).le
    have h2 := (le_div_iff₀ ht).1 (h1.trans (min_le_right ..))
    dsimp [g]
    refine ⟨mul_nonneg hw h0, ?_, ?_⟩
    · simpa using mul_le_mul_of_nonneg_left (h1.trans (min_le_left ..)) hw
    · nlinarith only [mul_le_mul_of_nonneg_left h2 hw]
  · have heq : (n:ℝ)/(n+2*(l:ℝ)) = p/(p+1) := by dsimp [p]; field_simp
    rw [heq]
    have hpos : 0 < p/(p+1) := by positivity
    nlinarith [mul_pos hpos (show 0 < 8/(33*(2*p+1)^2) by positivity)]

end Polya

