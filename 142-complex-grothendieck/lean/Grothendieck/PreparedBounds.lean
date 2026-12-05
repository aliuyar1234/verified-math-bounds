import Grothendieck.PreparedSpectrum

open Polynomial
open scoped Polynomial
namespace Grothendieck.Harmonic

private theorem shifted_bound {P : ℚ[X]} (hp : ∀ i, |P.coeff i|≤1) (d n : ℕ) :
    |(P*X^d).coeff n|≤1 := by
  rw [coeff_mul_X_pow']
  split <;> simp [hp]

set_option maxHeartbeats 1200000 in
private theorem step_bound {P : ℚ[X]} {p : ℚ} (h0 : 0≤p) (h1 : p≤1)
    (hp : ∀ i, |P.coeff i|≤1) (neg : Bool) (n : ℕ) : |(P*rationalPre p neg).coeff n|≤1 := by
  have he : P*(C (1-p)*X-C p*X^3)=C (1-p)*(P*X^1)-C p*(P*X^3) := by ring
  have hb : |(P*(C (1-p)*X-C p*X^3)).coeff n|≤1 := by
    rw [he,coeff_sub,coeff_C_mul,coeff_C_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg h0]
    linarith [mul_le_mul_of_nonneg_left (shifted_bound hp 1 n) (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left (shifted_bound hp 3 n) h0]
  cases neg
  · exact hb
  · change |(P*(-(C (1-p)*X-C p*X^3))).coeff n|≤1
    rwa [mul_neg,coeff_neg,abs_neg]

theorem preCoefficient_abs {p q : ℚ} (hp : 0≤p ∧ p≤1) (hq : 0≤q ∧ q≤1) (neg : Bool)
    (D E n : ℕ) : |preCoefficient p q neg n D E|≤1 := by
  have hD (d n : ℕ) : |((rationalPre p false)^d).coeff n|≤1 := by
    induction d generalizing n with
    | zero => by_cases hn : n=0 <;> simp [coeff_one,hn]
    | succ d ih =>
      rw [pow_succ]
      exact step_bound hp.1 hp.2 ih false n
  unfold preCoefficient
  induction E generalizing n with
  | zero => simpa using hD D n
  | succ E ih =>
    rw [pow_succ,← mul_assoc]
    exact step_bound hq.1 hq.2 ih neg n

end Grothendieck.Harmonic
