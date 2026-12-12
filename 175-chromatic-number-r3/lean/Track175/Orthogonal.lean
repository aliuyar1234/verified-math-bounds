module

public import Track175.Angular

@[expose] public section

/-! Orthogonality, with the normalization of the real spherical functions.
Multiplication by the coordinate is tridiagonal in the Legendre basis. -/
noncomputable section
namespace Track175.Legendre
open MeasureTheory Set Real
set_option maxHeartbeats 1500000

def pairing (m n : ℕ) := (∫ x in (-1:ℝ)..1, P x m * P x n) / 2

def middle (m n : ℕ) := (∫ x in (-1:ℝ)..1, x * P x m * P x n) / 2

theorem pairing_comm (m n : ℕ) : pairing m n = pairing n m := by
  simp only [pairing,mul_comm (P _ m)]

theorem middle_comm (m n : ℕ) : middle m n = middle n m := by
  simp only [middle,mul_right_comm _ (P _ m) (P _ n)]

theorem step_all (m : ℕ) (x : ℝ) :
    (2*(m:ℝ)+1)*x*P x m = (m+1:ℝ)*P x (m+1) + (m:ℝ)*P x (m-1) := by
  cases m with
  | zero => simp [P]
  | succ m =>
    rw [Nat.succ_sub_one]
    push_cast
    linarith [recurrence x m]

theorem middle_step (m n : ℕ) :
    (2*(m:ℝ)+1) * middle m n = (m+1:ℝ) * pairing (m+1) n + (m:ℝ) * pairing (m-1) n := by
  have ha : Continuous (fun x => (m+1:ℝ) * (P x (m+1) * P x n)) :=
    continuous_const.mul ((continuous_P _).mul (continuous_P _))
  have hb : Continuous (fun x => (m:ℝ) * (P x (m-1) * P x n)) :=
    continuous_const.mul ((continuous_P _).mul (continuous_P _))
  unfold middle pairing
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp
  linarith only [congrArg (fun z => z * P x n) (step_all m x)]

theorem orthogonal {m n : ℕ} (hmn : m < n) : pairing m n = 0 := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    cases m with
    | zero =>
      cases n with
      | zero => omega
      | succ n => simp only [pairing,P,one_mul,vanishing_integral,zero_div]
    | succ m =>
      have he := middle_step n m
      rw [pairing_comm (n+1),pairing_comm (n-1),ih m (by omega) (by omega),
        ih m (by omega) (by omega),mul_zero,mul_zero,add_zero] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by positivity)
      have ht := middle_step m n
      rw [middle_comm,hz,ih (m-1) (by omega) (by omega),mul_zero,mul_zero,add_zero] at ht
      exact (mul_eq_zero.mp ht.symm).resolve_left (by positivity)

theorem normalized (n : ℕ) : (2*(n:ℝ)+1)*pairing n n = 1 := by
  induction n with
  | zero => norm_num [pairing,P]
  | succ n ih =>
    have h := middle_step n (n+1)
    rw [orthogonal (show n-1 < n+1 by omega),mul_zero,add_zero] at h
    have k := middle_step (n+1) n
    rw [middle_comm,pairing_comm (n+1+1),orthogonal (show n < n+1+1 by omega),
      Nat.succ_sub_one,mul_zero,zero_add] at k
    apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
    have h1 := congrArg (fun x : ℝ => (2*((n+1:ℕ):ℝ)+1)*x) h
    have h2 := congrArg (fun x : ℝ => (2*(n:ℝ)+1)*x) k
    have h3 := congrArg (fun x : ℝ => (n+1:ℝ)*x) ih
    push_cast at *
    linarith only [h1,h2,h3]

end Track175.Legendre
