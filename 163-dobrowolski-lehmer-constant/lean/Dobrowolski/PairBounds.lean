import Dobrowolski.ReciprocalRadius

namespace Dobrowolski

open Finset Matrix Polynomial Real Alternants
open scoped ComplexConjugate

noncomputable def ordinaryLogCost (N r : ℕ) (z : ℂ) : ℝ :=
  2*r*N*log (max 1 ‖z‖) + (r:ℝ)^2*log N-log (gramJ r)

noncomputable def pairLogCost (N r : ℕ) (z : ℂ) : ℝ :=
  2*(r:ℝ)^2*(log (2*log ‖z‖)+log N)+2*log (gramJ r)-log (gramJ (r+r))

private theorem constant_jet (N r : ℕ) (z : ℂ) :
    jetBlock N (fun _ : Fin r => z) = derivativeBlock N r z := by
  ext i j
  change ((taylor z) (X^i.val)).coeff (previousCount (fun _ : Fin r => z) j j) = _
  have he : previousCount (fun _ : Fin r => z) j j=j.val := by simp [previousCount]
  rw [he,taylor_coeff]
  simp [derivativeBlock,X_pow_eq_monomial,eval_monomial]

theorem single_jet_exp {N r : ℕ} (hN : 0 < N) (hr : r ≤ N) {z : ℂ} (hz : z ≠ 0) :
    let B := jetBlock N (fun _ : Fin r => z)
    (B.conjTranspose*B).det.re ≤ exp (ordinaryLogCost N r z) := by
  rw [constant_jet]
  have h := gram_block_radius_bound N r hz
  have hJ := gramJ_pos r
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  let Z := max 1 ‖z‖
  have hZ : 1 ≤ Z := le_max_left ..
  have hZ₀ := zero_lt_one.trans_le hZ
  have Hg : 0 ≤ gramAtOne N r := by rw [gramAtOne_choose hr]; exact prod_nonneg fun _ _ => by positivity
  have hu : Z^(2*r*(N-r))*gramAtOne N r ≤ Z^(2*r*N)*((N:ℝ)^(r^2)/gramJ r) :=
    mul_le_mul (pow_le_pow_right₀ hZ (Nat.mul_le_mul_left _ (Nat.sub_le ..))) (gramAtOne_le hr) Hg (by positivity)
  have he : log (Z^(2*r*N)*((N:ℝ)^(r^2)/gramJ r)) = ordinaryLogCost N r z := by
    rw [log_mul (pow_ne_zero _ hZ₀.ne') (div_ne_zero (pow_ne_zero _ hNp.ne') hJ.ne'),
      log_div (pow_ne_zero _ hNp.ne') hJ.ne',log_pow,log_pow]
    unfold ordinaryLogCost
    push_cast
    dsimp [Z]
    ring
  rw [← he,exp_log (by positivity)]
  exact h.trans hu

/-- After discarding the finite Gram corrections, combining two actual
reciprocal nodes adds one explicit logarithmic term to their ordinary costs. -/
theorem paired_jet_exp {N r : ℕ} (hN : 0 < N) (hr : r+r ≤ N) {z : ℂ} (hz : 1 < ‖z‖) :
    let w := (conj z)⁻¹
    let B := jetBlock N (pairNodes r z w)
    (B.conjTranspose*B).det.re ≤ exp (ordinaryLogCost N r z + ordinaryLogCost N r w + pairLogCost N r z) := by
  let w := (conj z)⁻¹
  let u := log ‖z‖
  have hu : 0 < u := log_pos hz
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hw : ‖w‖ ≤ 1 := by rw [show ‖w‖=‖z‖⁻¹ by simp [w]]; exact inv_le_one_of_one_le₀ hz.le
  have h := gram_reciprocal_pair hr hz
  have hE : exp (2*u*r*(N-r:ℕ)) ≤ exp (2*u*r*N) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity))
  have hg : 0 ≤ gramAtOne N (r+r) := by rw [gramAtOne_choose hr]; exact prod_nonneg fun _ _ => by positivity
  let U := (2*u)^(2*r^2)*exp (2*u*r*N)*((N:ℝ)^((r+r)^2)/gramJ (r+r))
  have hupper : (2*u)^(2*r^2)*exp (2*u*r*(N-r:ℕ))*gramAtOne N (r+r) ≤ U :=
    mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) (gramAtOne_le hr) hg (by positivity)
  have hJ := gramJ_pos (r+r)
  have hp : 0 < U := by dsimp [U]; positivity
  have hlog : log U = ordinaryLogCost N r z+ordinaryLogCost N r w+pairLogCost N r z := by
    dsimp only [U]
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_div (by positivity) hJ.ne',log_pow,log_pow,log_exp]
    simp only [ordinaryLogCost,pairLogCost,max_eq_right hz.le,max_eq_left hw,log_one,mul_zero,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_pow,u]
    ring
  change _ ≤ exp (ordinaryLogCost N r z+ordinaryLogCost N r w+pairLogCost N r z)
  rw [← hlog,exp_log hp]
  exact h.trans hupper

end Dobrowolski
