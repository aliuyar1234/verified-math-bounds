import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

namespace Dobrowolski

open Polynomial

noncomputable def traceQuadratic (t : ℂ) : Polynomial ℂ := X^2 - C t * X + 1

private theorem traceQuadratic_degree (t : ℂ) : (traceQuadratic t).natDegree = 2 := by
  unfold traceQuadratic
  compute_degree!

private theorem traceQuadratic_monic (t : ℂ) : (traceQuadratic t).Monic := by
  unfold traceQuadratic
  monicity!

theorem traceQuadratic_discr (t : ℂ) : (traceQuadratic t).discr = t^2 - 4 := by
  rw [discr_of_degree_eq_two (by
    rw [degree_eq_natDegree (traceQuadratic_monic t).ne_zero, traceQuadratic_degree]; rfl)]
  simp [traceQuadratic, coeff_X_pow, coeff_one]

theorem traceQuadratic_resultant (t u : ℂ) :
    (traceQuadratic t).resultant (traceQuadratic u) = (t-u)^2 := by
  rw [traceQuadratic_degree, traceQuadratic_degree]
  have h : traceQuadratic u = C (t-u)*X + traceQuadratic t * 1 := by
    simp [traceQuadratic, map_sub]; ring
  have hx : (traceQuadratic t).resultant X 2 1 = 1 := by
    have hr := resultant_X_sub_C_right (traceQuadratic t) 2 0
      ((traceQuadratic_degree t).le)
    rw [show (C (0 : ℂ) : Polynomial ℂ) = 0 from C_0, sub_zero] at hr
    simpa [traceQuadratic] using hr
  rw [h, resultant_add_mul_right _ _ _ _ _ (by simp) (traceQuadratic_degree t).le,
    resultant_C_mul_right, show 2 = 1 + 1 by rfl]
  rw [resultant_add_right_deg _ _ _ _ _ (by simp), hx]
  simp [traceQuadratic, coeff_X_pow, coeff_one]

private theorem monic_resultant (p q : Polynomial ℂ) (hp : p.Monic) :
    p.resultant q = (p.roots.map q.eval).prod := by
  rw [resultant_eq_prod_eval p q q.natDegree le_rfl (IsAlgClosed.splits p),
    hp.leadingCoeff, one_pow, one_mul]

private theorem monic_discr_norm (p : Polynomial ℂ) (hp : p.Monic) :
    ‖p.discr‖ = ‖(p.roots.map p.derivative.eval).prod‖ := by
  by_cases hd : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd]
    simp
  have h := resultant_deriv (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd))
    (f := p)
  rw [resultant_eq_prod_eval p _ _ p.natDegree_derivative_le (IsAlgClosed.splits p),
    hp.leadingCoeff, one_pow, one_mul, mul_one] at h
  simpa [norm_mul, norm_pow] using (congrArg norm h).symm

theorem monic_discr_mul_norm (p q : Polynomial ℂ) (hp : p.Monic) (hq : q.Monic) :
    ‖(p*q).discr‖ = ‖p.discr‖ * ‖q.discr‖ * ‖p.resultant q‖^2 := by
  have hsym : ‖q.resultant p‖ = ‖p.resultant q‖ := by
    simpa [norm_mul, norm_pow] using congrArg norm (resultant_comm q p q.natDegree p.natDegree)
  have evaluate (f g : Polynomial ℂ) :
      f.roots.map (f*g).derivative.eval = f.roots.map (fun x => f.derivative.eval x * g.eval x) := by
    apply Multiset.map_congr rfl
    intro x hx
    simp [derivative_mul, (mem_roots'.mp hx).2.eq_zero]
  rw [monic_discr_norm _ (hp.mul hq), roots_mul (mul_ne_zero hp.ne_zero hq.ne_zero),
    Multiset.map_add, Multiset.prod_add, evaluate p q]
  conv_lhs => arg 1; arg 2; rw [mul_comm p q, evaluate q p]
  rw [Multiset.prod_map_mul, Multiset.prod_map_mul, ← monic_resultant p q hp,
    ← monic_resultant q p hq]
  simp only [norm_mul, hsym, monic_discr_norm p hp, monic_discr_norm q hq]
  ring

/-- Substitute x + x⁻¹ in a monic trace polynomial and clear the denominator,
by replacing each linear factor by its reciprocal quadratic. -/
noncomputable def traceLift (T : Polynomial ℂ) : Polynomial ℂ :=
  (T.roots.map traceQuadratic).prod

private noncomputable def linearProduct (s : Multiset ℂ) : Polynomial ℂ :=
  (s.map (fun t => X - C t)).prod

private noncomputable def quadraticProduct (s : Multiset ℂ) : Polynomial ℂ :=
  (s.map traceQuadratic).prod

private theorem linearProduct_cons (t : ℂ) (s : Multiset ℂ) :
    linearProduct (t ::ₘ s) = (X-C t)*linearProduct s := by simp [linearProduct]

private theorem quadraticProduct_cons (t : ℂ) (s : Multiset ℂ) :
    quadraticProduct (t ::ₘ s) = traceQuadratic t * quadraticProduct s := by simp [quadraticProduct]

private theorem linearProduct_monic (s : Multiset ℂ) : (linearProduct s).Monic :=
  monic_multiset_prod_of_monic _ _ (fun t _ => monic_X_sub_C t)

private theorem quadraticProduct_monic (s : Multiset ℂ) : (quadraticProduct s).Monic :=
  monic_multiset_prod_of_monic _ _ (fun t _ => traceQuadratic_monic t)

private theorem traceQuadratic_product_resultant (t : ℂ) (s : Multiset ℂ) :
    (traceQuadratic t).resultant (quadraticProduct s) = ((linearProduct s).eval t)^2 := by
  induction s using Multiset.induction_on with
  | empty => simp [quadraticProduct, linearProduct]
  | cons u s ih =>
    have hdeg := natDegree_mul (traceQuadratic_monic u).ne_zero (quadraticProduct_monic s).ne_zero
    rw [quadraticProduct_cons, linearProduct_cons]
    rw [hdeg, resultant_mul_right _ _ _ _ le_rfl, traceQuadratic_resultant, ih, eval_mul,
      eval_sub, eval_X, eval_C, mul_pow]

private theorem quadraticProduct_discr (s : Multiset ℂ) :
    ‖(quadraticProduct s).discr‖ =
      ‖(linearProduct s).discr‖^2 *
        ‖(linearProduct s).eval 2 * (linearProduct s).eval (-2)‖ := by
  induction s using Multiset.induction_on with
  | empty =>
    have h1 : (1 : Polynomial ℂ).discr = 1 := by rw [← C_1, discr_C]
    simp [linearProduct, quadraticProduct, h1]
  | cons t s ih =>
    have hr : (X-C t).resultant (linearProduct s) = (linearProduct s).eval t := by
      rw [monic_resultant _ _ (monic_X_sub_C t)]; simp
    have hl : (X-C t).discr = 1 := discr_of_degree_eq_one (degree_X_sub_C _)
    have hfac : ‖t^2-4‖ = ‖2-t‖*‖-2-t‖ := by
      rw [← norm_mul]; congr 1; ring
    rw [quadraticProduct_cons, linearProduct_cons]
    rw [monic_discr_mul_norm _ _ (traceQuadratic_monic t) (quadraticProduct_monic s),
      monic_discr_mul_norm _ _ (monic_X_sub_C t) (linearProduct_monic s), ih,
      traceQuadratic_product_resultant, traceQuadratic_discr, hfac, hr, hl]
    simp only [norm_one, one_mul, norm_mul, norm_pow, eval_mul, eval_sub, eval_X, eval_C]
    ring

private theorem quadraticProduct_eval (s : Multiset ℂ) {z : ℂ} (hz : z ≠ 0) :
    (quadraticProduct s).eval z = z^s.card * (linearProduct s).eval (z + z⁻¹) := by
  induction s using Multiset.induction_on with
  | empty => simp [quadraticProduct, linearProduct]
  | cons t s ih =>
    have hq : (traceQuadratic t).eval z = z * (z + z⁻¹ - t) := by
      simp only [traceQuadratic, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one]
      field_simp
      ring
    rw [quadraticProduct_cons, linearProduct_cons, eval_mul, hq, ih, eval_mul,
      eval_sub, eval_X, eval_C, Multiset.card_cons, pow_succ]
    ring

theorem traceLift_eval (T : Polynomial ℂ) (hT : T.Monic) {z : ℂ} (hz : z ≠ 0) :
    (traceLift T).eval z = z^T.natDegree * T.eval (z+z⁻¹) := by
  have ht : linearProduct T.roots = T := by
    simpa [linearProduct, hT.leadingCoeff] using (IsAlgClosed.splits T).eq_prod_roots.symm
  simpa only [ht, (IsAlgClosed.splits T).natDegree_eq_card_roots, traceLift, quadraticProduct]
    using quadraticProduct_eval T.roots hz


theorem traceLift_discr_norm (T : Polynomial ℂ) (hT : T.Monic) :
    ‖(traceLift T).discr‖ = ‖T.discr‖^2 * ‖T.eval 2 * T.eval (-2)‖ := by
  have ht : linearProduct T.roots = T := by
    simpa [linearProduct, hT.leadingCoeff] using (IsAlgClosed.splits T).eq_prod_roots.symm
  simpa only [ht, traceLift, quadraticProduct] using quadraticProduct_discr T.roots

theorem traceLift_discr_floor (T : Polynomial ℤ) (hm : T.Monic)
    (h₂ : T.eval 2 ≠ 0) (hn₂ : T.eval (-2) ≠ 0) :
    ‖(T.map (Int.castRingHom ℂ)).discr‖^2 ≤
      ‖(traceLift (T.map (Int.castRingHom ℂ))).discr‖ := by
  let f := Int.castRingHom ℂ
  have he (k : ℤ) : (T.map f).eval (f k) = f (T.eval k) :=
    (Polynomial.eval_map ..).trans (Polynomial.eval₂_hom ..)
  have hc : ‖(T.map f).eval 2 * (T.map f).eval (-2)‖ =
      |((T.eval 2 * T.eval (-2) : ℤ) : ℝ)| := by
    have hp : (T.map f).eval 2 = f (T.eval 2) := by simpa [f] using he 2
    have hn : (T.map f).eval (-2) = f (T.eval (-2)) := by simpa [f] using he (-2)
    rw [hp, hn, ← map_mul]
    exact Complex.norm_intCast _
  have h : (1:ℝ) ≤ |((T.eval 2 * T.eval (-2) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (mul_ne_zero h₂ hn₂)
  rw [traceLift_discr_norm _ (hm.map f), hc]
  exact le_mul_of_one_le_right (sq_nonneg _) h

end Dobrowolski
