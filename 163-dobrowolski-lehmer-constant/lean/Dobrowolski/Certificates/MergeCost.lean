import Dobrowolski.Certificates.RationalLog
import Dobrowolski.Certificates.Profile

namespace Dobrowolski.Certificates

open Real

/-- Binary certificate for the ratio of the two integer Gram constants. -/
def gramGain (r j : ℕ) : Prop := 2^j*(gramIntegers r).1^2 ≤ (gramIntegers (r+r)).1

instance (r j : ℕ) : Decidable (gramGain r j) := by unfold gramGain; infer_instance

/-- Rational upper bound on the extra radial cost in the denominator. -/
def penaltyValid (r j : ℕ) (s : PrimeProfile.Stats) (extra : ℚ) : Prop :=
  0 < extra ∧
  (2065/725*logHi (1725/1000))*s.squares/(r:ℚ)^2-1-j*0.6931471803/(2*(r:ℚ)^2) ≤
    logLo (extra/(4*s.mass*(r:ℚ)^2))

instance (r j : ℕ) (s : PrimeProfile.Stats) (extra : ℚ) : Decidable (penaltyValid r j s extra) := by
  unfold penaltyValid; infer_instance

theorem penalty_le {r j : ℕ} {s : PrimeProfile.Stats} {extra : ℚ}
    (hr : 0 < r) (hs : 0 < (s.mass:ℝ)) (hg : gramGain r j) (hp : penaltyValid r j s extra) :
    let a : ℝ := r
    let C := exp ((log (gramJ (r+r))-2*log (gramJ r))/(2*a^2))
    4*s.mass*a^2/C*exp (2065/725*log (1725/1000)*s.squares/a^2-1) ≤ (extra:ℝ) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hmass : 0 < s.mass := by exact_mod_cast hs
  have H : (2:ℝ)^j*gramJ r^2 ≤ gramJ (r+r) := by
    rw [← (gramIntegers_spec r).1,← (gramIntegers_spec (r+r)).1]
    exact_mod_cast hg
  have hl := log_le_log (mul_pos (by positivity) (sq_pos_of_pos (gramJ_pos r))) H
  rw [log_mul (by positivity) (sq_pos_of_pos (gramJ_pos r)).ne',log_pow,log_pow] at hl
  have hj : (j:ℝ)*0.6931471803 ≤ log (gramJ (r+r))-2*log (gramJ r) := by
    simp only [Nat.cast_ofNat] at hl
    linarith only [hl,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)]
  have he := hp.1
  have hcert := (Rat.cast_le (K := ℝ)).mpr hp.2
  push_cast at hcert
  have hlog := (rational_log_bounds (q := (1725/1000)) (by norm_num)).2
  push_cast at hlog
  have hq : (0:ℚ) < extra/(4*s.mass*(r:ℚ)^2) := div_pos he (by positivity)
  have hlo := (rational_log_bounds hq).1
  push_cast at hlo
  have hhalf := div_le_div_of_nonneg_right hj (by positivity : 0 ≤ 2*(r:ℝ)^2)
  have hsl := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (2065/725:ℝ)*s.squares/(r:ℝ)^2)
  let c := (log (gramJ (r+r))-2*log (gramJ r))/(2*(r:ℝ)^2)
  let v := 2065/725*log (1725/1000)*s.squares/(r:ℝ)^2-1
  have ht : v-c ≤ log ((extra:ℝ)/(4*s.mass*(r:ℝ)^2)) := by
    dsimp [v,c]
    linear_combination hsl+hhalf+hcert+hlo
  have hE := exp_le_exp.mpr ht
  rw [exp_sub,exp_log (by exact_mod_cast hq : 0 < (extra:ℝ)/(4*s.mass*(r:ℝ)^2))] at hE
  have HE := (le_div_iff₀ (by positivity : 0 < 4*(s.mass:ℝ)*(r:ℝ)^2)).mp hE
  change 4*(s.mass:ℝ)*(r:ℝ)^2/exp c*exp v ≤ _
  convert HE using 1
  ring

end Dobrowolski.Certificates
