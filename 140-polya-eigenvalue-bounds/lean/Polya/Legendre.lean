import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
noncomputable section
namespace Polya.Legendre
open Polynomial Set

/-- Shifted Legendre polynomials in the sign convention used by the
certificate. The hierarchy uses only degrees zero through twelve. -/
def mode : ℕ → ℝ[X]
  | 0 => (1:ℝ[X])*X^0
  | 1 => (-1:ℝ[X])*X^0+(2:ℝ[X])*X^1
  | 2 => (1:ℝ[X])*X^0+(-6:ℝ[X])*X^1+(6:ℝ[X])*X^2
  | 3 => (-1:ℝ[X])*X^0+(12:ℝ[X])*X^1+(-30:ℝ[X])*X^2+(20:ℝ[X])*X^3
  | 4 => (1:ℝ[X])*X^0+(-20:ℝ[X])*X^1+(90:ℝ[X])*X^2+(-140:ℝ[X])*X^3+(70:ℝ[X])*X^4
  | 5 => (-1:ℝ[X])*X^0+(30:ℝ[X])*X^1+(-210:ℝ[X])*X^2+(560:ℝ[X])*X^3+(-630:ℝ[X])*X^4+(252:ℝ[X])*X^5
  | 6 => (1:ℝ[X])*X^0+(-42:ℝ[X])*X^1+(420:ℝ[X])*X^2+(-1680:ℝ[X])*X^3+(3150:ℝ[X])*X^4+(-2772:ℝ[X])*X^5+(924:ℝ[X])*X^6
  | 7 => (-1:ℝ[X])*X^0+(56:ℝ[X])*X^1+(-756:ℝ[X])*X^2+(4200:ℝ[X])*X^3+(-11550:ℝ[X])*X^4+(16632:ℝ[X])*X^5+(-12012:ℝ[X])*X^6+(3432:ℝ[X])*X^7
  | 8 => (1:ℝ[X])*X^0+(-72:ℝ[X])*X^1+(1260:ℝ[X])*X^2+(-9240:ℝ[X])*X^3+(34650:ℝ[X])*X^4+(-72072:ℝ[X])*X^5+(84084:ℝ[X])*X^6+(-51480:ℝ[X])*X^7+(12870:ℝ[X])*X^8
  | 9 => (-1:ℝ[X])*X^0+(90:ℝ[X])*X^1+(-1980:ℝ[X])*X^2+(18480:ℝ[X])*X^3+(-90090:ℝ[X])*X^4+(252252:ℝ[X])*X^5+(-420420:ℝ[X])*X^6+(411840:ℝ[X])*X^7+(-218790:ℝ[X])*X^8+(48620:ℝ[X])*X^9
  | 10 => (1:ℝ[X])*X^0+(-110:ℝ[X])*X^1+(2970:ℝ[X])*X^2+(-34320:ℝ[X])*X^3+(210210:ℝ[X])*X^4+(-756756:ℝ[X])*X^5+(1681680:ℝ[X])*X^6+(-2333760:ℝ[X])*X^7+(1969110:ℝ[X])*X^8+(-923780:ℝ[X])*X^9+(184756:ℝ[X])*X^10
  | 11 => (-1:ℝ[X])*X^0+(132:ℝ[X])*X^1+(-4290:ℝ[X])*X^2+(60060:ℝ[X])*X^3+(-450450:ℝ[X])*X^4+(2018016:ℝ[X])*X^5+(-5717712:ℝ[X])*X^6+(10501920:ℝ[X])*X^7+(-12471030:ℝ[X])*X^8+(9237800:ℝ[X])*X^9+(-3879876:ℝ[X])*X^10+(705432:ℝ[X])*X^11
  | 12 => (1:ℝ[X])*X^0+(-156:ℝ[X])*X^1+(6006:ℝ[X])*X^2+(-100100:ℝ[X])*X^3+(900900:ℝ[X])*X^4+(-4900896:ℝ[X])*X^5+(17153136:ℝ[X])*X^6+(-39907296:ℝ[X])*X^7+(62355150:ℝ[X])*X^8+(-64664600:ℝ[X])*X^9+(42678636:ℝ[X])*X^10+(-16224936:ℝ[X])*X^11+(2704156:ℝ[X])*X^12
  | _ => 0

private def energy (q : ℝ) (P : ℝ[X]) :=
  C q * P^2 + X*(1-X)*P.derivative^2

private theorem sonin (q : ℝ) (P : ℝ[X]) (hq : 0<q)
    (ode : X*(1-X)*P.derivative.derivative + (1-2*X)*P.derivative+C q*P = 0)
    (e0 : (P.eval 0)^2=1) (e1 : (P.eval 1)^2=1) {x : ℝ} (hx : x∈Icc 0 1) :
    |P.eval x| ≤ 1 := by
  let F := energy q P
  have der : F.derivative = (2*X-1)*P.derivative^2 := by
    dsimp [F,energy]
    simp only [derivative_add,derivative_mul,derivative_pow,derivative_C,derivative_X,derivative_one,
      derivative_sub]
    apply Polynomial.funext
    intro z
    have eq := congrArg (Polynomial.eval z) ode
    simp at eq ⊢
    linear_combination 2*(P.derivative.eval z)*eq
  have ed (t : ℝ) : deriv (fun z => F.eval z) t = (2*t-1)*(P.derivative.eval t)^2 := by
    rw [F.deriv,der]; simp
  have endpoints : F.eval 0 = q ∧ F.eval 1 = q := by simp [F,energy,e0,e1]
  have bounded : F.eval x ≤ q := by
    rcases le_total x (1/2:ℝ) with h|h
    · have hM : AntitoneOn (fun z => F.eval z) (Icc 0 (1/2:ℝ)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc ..) F.continuous.continuousOn F.differentiable.differentiableOn
        intro z hz
        rw [ed]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(interior_subset hz).2]) (sq_nonneg _)
      exact (hM ⟨le_rfl,by norm_num⟩ ⟨hx.1,h⟩ hx.1).trans_eq endpoints.1
    · have hM : MonotoneOn (fun z => F.eval z) (Icc (1/2:ℝ) 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc ..) F.continuous.continuousOn F.differentiable.differentiableOn
        intro z hz
        rw [ed]
        exact mul_nonneg (by linarith [(interior_subset hz).1]) (sq_nonneg _)
      exact (hM ⟨h,hx.2⟩ ⟨by norm_num,le_rfl⟩ hx.2).trans_eq endpoints.2
  have below := mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sq_nonneg (P.derivative.eval x))
  simp [F,energy] at bounded
  have p2 : (P.eval x)^2 ≤ 1 := by
    apply le_of_mul_le_mul_left (a:=q) _ hq
    linarith
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (P.eval x+1)],by nlinarith [sq_nonneg (P.eval x-1)]⟩

set_option maxHeartbeats 6000000 in
theorem mode_bounded (n : ℕ) (hn : n≤12) {x : ℝ} (hx : x∈Icc 0 1) : |(mode n).eval x|≤1 := by
  cases n with
  | zero => simp [mode]
  | succ n =>
    have hn' : n ≤ 11 := by omega
    apply sonin ((n+1:ℝ)*(n+2)) (mode (n+1)) (by positivity) _ _ _ hx
    · apply Polynomial.funext
      intro z
      interval_cases n <;> norm_num [mode,derivative_add,derivative_mul,derivative_pow,derivative_neg] <;> ring
    all_goals interval_cases n <;> norm_num [mode,derivative_add,derivative_mul,derivative_pow,derivative_neg] <;> ring

/-- Exact triangular monomial-to-modal change of basis at every degree
used by the global and local moment coordinates. -/
def monomialExpansion : ℕ → ℝ[X]
  | 0 => C (1/1:ℝ)*mode 0
  | 1 => C (1/2:ℝ)*mode 0+C (1/2:ℝ)*mode 1
  | 2 => C (1/3:ℝ)*mode 0+C (1/2:ℝ)*mode 1+C (1/6:ℝ)*mode 2
  | 3 => C (1/4:ℝ)*mode 0+C (9/20:ℝ)*mode 1+C (1/4:ℝ)*mode 2+C (1/20:ℝ)*mode 3
  | 4 => C (1/5:ℝ)*mode 0+C (2/5:ℝ)*mode 1+C (2/7:ℝ)*mode 2+C (1/10:ℝ)*mode 3+C (1/70:ℝ)*mode 4
  | 5 => C (1/6:ℝ)*mode 0+C (5/14:ℝ)*mode 1+C (25/84:ℝ)*mode 2+C (5/36:ℝ)*mode 3+C (1/28:ℝ)*mode 4+C (1/252:ℝ)*mode 5
  | 6 => C (1/7:ℝ)*mode 0+C (9/28:ℝ)*mode 1+C (25/84:ℝ)*mode 2+C (1/6:ℝ)*mode 3+C (9/154:ℝ)*mode 4+C (1/84:ℝ)*mode 5+C (1/924:ℝ)*mode 6
  | 7 => C (1/8:ℝ)*mode 0+C (7/24:ℝ)*mode 1+C (7/24:ℝ)*mode 2+C (49/264:ℝ)*mode 3+C (7/88:ℝ)*mode 4+C (7/312:ℝ)*mode 5+C (1/264:ℝ)*mode 6+C (1/3432:ℝ)*mode 7
  | 8 => C (1/9:ℝ)*mode 0+C (4/15:ℝ)*mode 1+C (28/99:ℝ)*mode 2+C (98/495:ℝ)*mode 3+C (14/143:ℝ)*mode 4+C (4/117:ℝ)*mode 5+C (4/495:ℝ)*mode 6+C (1/858:ℝ)*mode 7+C (1/12870:ℝ)*mode 8
  | 9 => C (1/10:ℝ)*mode 0+C (27/110:ℝ)*mode 1+C (3/11:ℝ)*mode 2+C (147/715:ℝ)*mode 3+C (81/715:ℝ)*mode 4+C (3/65:ℝ)*mode 5+C (3/220:ℝ)*mode 6+C (27/9724:ℝ)*mode 7+C (1/2860:ℝ)*mode 8+C (1/48620:ℝ)*mode 9
  | 10 => C (1/11:ℝ)*mode 0+C (5/22:ℝ)*mode 1+C (75/286:ℝ)*mode 2+C (30/143:ℝ)*mode 3+C (18/143:ℝ)*mode 4+C (3/52:ℝ)*mode 5+C (15/748:ℝ)*mode 6+C (25/4862:ℝ)*mode 7+C (5/5434:ℝ)*mode 8+C (1/9724:ℝ)*mode 9+C (1/184756:ℝ)*mode 10
  | 11 => C (1/12:ℝ)*mode 0+C (11/52:ℝ)*mode 1+C (275/1092:ℝ)*mode 2+C (11/52:ℝ)*mode 3+C (99/728:ℝ)*mode 4+C (121/1768:ℝ)*mode 5+C (11/408:ℝ)*mode 6+C (275/33592:ℝ)*mode 7+C (11/5928:ℝ)*mode 8+C (11/37128:ℝ)*mode 9+C (1/33592:ℝ)*mode 10+C (1/705432:ℝ)*mode 11
  | 12 => C (1/13:ℝ)*mode 0+C (18/91:ℝ)*mode 1+C (22/91:ℝ)*mode 2+C (11/52:ℝ)*mode 3+C (891/6188:ℝ)*mode 4+C (121/1547:ℝ)*mode 5+C (11/323:ℝ)*mode 6+C (99/8398:ℝ)*mode 7+C (11/3458:ℝ)*mode 8+C (1/1547:ℝ)*mode 9+C (9/96577:ℝ)*mode 10+C (1/117572:ℝ)*mode 11+C (1/2704156:ℝ)*mode 12
  | _ => 0

set_option maxHeartbeats 4000000 in
theorem monomial_expansion (n : ℕ) (hn : n≤12) : monomialExpansion n = X^n := by
  apply Polynomial.funext
  intro x
  interval_cases n <;> norm_num [mode,monomialExpansion] <;> ring

end Polya.Legendre
