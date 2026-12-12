module

public import FEI.Rates
public import FEI.Boundary
public import FEI.Remainder

/-! The nonempty pair estimate in (F3). Use unnormalized derivative
coefficients, so the two increments are the centered signs times Y. -/
@[expose] public section
noncomputable section
namespace FEI
open Real

private def residual (x z : ℝ) := G (x+z) - G x - z * G' x
private def binaryCost (u : ℝ) := (1+u^2)*log (1+u^2) - u^2*log (u^2)

private theorem entropy_scaled (x u M : ℝ) (hu : x^2 = u^2 * M) :
    ent (x^2) + ent M - ent (x^2 + M) = M * binaryCost u := by
  rw [hu,show u^2*M + M = (1+u^2)*M by ring,ent_mul,ent_mul]
  unfold binaryCost ent
  ring

private theorem drift_lower {t : ℝ} (ht : t ∈ interiorTime) : 2 ≤ drift t := by
  have ha := exp_le_exp.mpr ht.2
  rw [exp_log (by norm_num)] at ha
  have hz : 0 ≤ 2*exp (-t)-1 := by rw [exp_neg]; field_simp; linarith
  unfold drift
  linarith only [hz]

private theorem interior_moments {a b z w M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₂ : a*z^2 + b*w^2 = M) (h₃ : a*z^3 + b*w^3 = 0)
    (h₄ : a*z^4 + b*w^4 = M^2) (hm : 0 < M) (x : ℝ) :
    a * residual x z + b * residual x w ≤ M * (3 + log (x^2+M/6)) := by
  let r := x^2 + M/6
  have hr : 0 < r := by unfold r; positivity
  apply (add_le_add (mul_le_mul_of_nonneg_left (rem_square x z hr) ha)
    (mul_le_mul_of_nonneg_left (rem_square x w hr) hb)).trans
  apply le_of_eq
  calc
    _ = (a*z^2 + b*w^2) * (2 + log r) +
        ((a*z^2 + b*w^2) * x^2 + 2*x*(a*z^3 + b*w^3)/3 +
          (a*z^4 + b*w^4)/6) / r := by ring
    _ = _ := by
      rw [h₂,h₃,h₄,show M*x^2 + 2*x*0/3 + M^2/6 = M*r by unfold r; ring,
        mul_div_cancel_right₀ _ hr.ne']
      unfold r
      ring

private theorem interior_scaled {x u M t : ℝ} (ht : t ∈ interiorTime)
    (hm : 0 < M) (hu : x^2 = u^2*M) :
    3 + log (x^2 + M/6) ≤ binaryCost u + drift t + log M := by
  rw [hu,show u^2*M + M/6 = (u^2+1/6)*M by ring,
    log_mul (by positivity) hm.ne',binaryCost]
  linarith only [interior_log (u := u),drift_lower ht]

private theorem boundary_scaled {x u M t z c : ℝ}
    (hm : 0 < M) (hu : u = |x|/√M) (he : z^2 = (2*exp (-t)-1)*M)
    (hc : 0 ≤ c) (h₂ : c*z^2 = M) :
    c * residual x z ≤ M * (binaryCost u + drift t + log M) := by
  have hz : z ≠ 0 := by intro h; simp [h] at h₂; exact hm.ne h₂
  let b := |z|/√M/3
  have hs := sqrt_pos.mpr hm
  have hb : 0 < b := by unfold b; positivity
  have hb₂ : b^2 = (2*exp (-t)-1)/9 := by
    unfold b
    rw [div_pow,div_pow,sq_abs,sq_sqrt hm.le,he,mul_div_cancel_right₀ _ hm.ne']
    norm_num
  have hu' : 0 ≤ u := by rw [hu]; positivity
  have hp := add_pos_of_nonneg_of_pos hu' hb
  have h := boundary_log_all hp
  have hlog : 2*log (√M) = log M := by rw [Real.log_sqrt hm.le]; ring
  have hr : 0 < |x|+|z|/3 := by positivity
  have hr' : |x|+|z|/3 = (u+b)*√M := by rw [hu]; unfold b; field_simp
  have h₁ := rem_abs x z hr
  rw [mul_div_cancel_right₀ _ hr.ne',hr',log_mul hp.ne' hs.ne'] at h₁
  apply (mul_le_mul_of_nonneg_left h₁ hc).trans
  rw [← mul_assoc,h₂]
  apply mul_le_mul_of_nonneg_left _ hm.le
  unfold binaryCost drift
  linarith only [h,hlog,hb₂]

private theorem scaled_loss {p : Bias} {t : ℝ} (w : BitRates p t) (ht : t ∈ interiorTime)
    (X Y : ℝ) {M u : ℝ} (hm : 0 < M) (hM : M = bitVar p * Y^2)
    (hu : u = |X|/√M) (hx : X^2 = u^2*M) :
    w.lo * residual X ((-2*p.val)*Y) + w.hi * residual X ((2-2*p.val)*Y) ≤
      M * (binaryCost u + drift t + log M) := by
  have h₂ : w.lo * ((-2*p.val)*Y)^2 + w.hi * ((2-2*p.val)*Y)^2 = M := by
    rw [hM,← w.second]
    ring
  have hp := w.pos
  have hq := sub_pos.mpr w.lt
  rcases w.kind with ⟨_,hl,hh⟩|⟨_,he,hl⟩|⟨_,he,hh⟩
  · have h₃ : w.lo * ((-2*p.val)*Y)^3 + w.hi * ((2-2*p.val)*Y)^3 = 0 := by
      rw [hl,hh]
      field_simp
      ring
    have h₄ : w.lo * ((-2*p.val)*Y)^4 + w.hi * ((2-2*p.val)*Y)^4 = M^2 := by
      rw [hl,hh,hM,bitVar]
      field_simp
      ring
    apply (interior_moments w.lo_nn w.hi_nn h₂ h₃ h₄ hm X).trans
    exact mul_le_mul_of_nonneg_left (interior_scaled ht hm hx) hm.le
  · rw [hl,zero_mul,zero_add] at h₂ ⊢
    apply boundary_scaled hm hu _ w.hi_nn h₂
    rw [exp_neg,← he,hM,bitVar]
    field_simp
    ring
  · rw [hh,zero_mul,add_zero] at h₂ ⊢
    apply boundary_scaled hm hu _ w.lo_nn h₂
    rw [exp_neg,← he,hM,bitVar,show 2-2*p.val = 2*(1-p.val) by ring]
    field_simp
    ring

theorem pair_loss {p : Bias} {t : ℝ} (w : BitRates p t) (ht : t ∈ interiorTime) (X Y : ℝ) :
    w.lo * (G (X+(-2*p.val)*Y) - G X) + w.hi * (G (X+(2-2*p.val)*Y) - G X) -
      w.β * Y * G' X - bitVar p * G Y ≤
    ent (X^2) + ent (bitVar p * Y^2) - ent (X^2 + bitVar p * Y^2) +
      bitVar p * Y^2 * log (bitVar p) + drift t * (bitVar p * Y^2) := by
  by_cases hy : Y = 0
  · simp [hy,ent,G]
  have hv : 0 < bitVar p := mul_pos (mul_pos (by norm_num) w.pos) (sub_pos.mpr w.lt)
  let M := bitVar p * Y^2
  have hm : 0 < M := mul_pos hv (sq_pos_of_ne_zero hy)
  let u := |X|/√M
  have hx : X^2 = u^2*M := by
    unfold u
    rw [div_pow,sq_abs,sq_sqrt hm.le,div_mul_cancel₀ _ hm.ne']
  have h := scaled_loss w ht X Y hm rfl rfl hx
  have he := entropy_scaled X u M hx
  have hlog : M * log M = M * log (bitVar p) + bitVar p * G Y := by
    unfold M G
    rw [log_mul hv.ne' (pow_ne_zero _ hy)]
    ring
  rw [← w.first]
  unfold residual at h
  change _ ≤ ent (X^2) + ent M - ent (X^2 + M) + M * log (bitVar p) + drift t * M
  linarith only [h,he,hlog]

end FEI
