import Grothendieck.HarmonicWitness
import Grothendieck.SparseProjection
import Grothendieck.PureSeries

open Polynomial
open scoped Polynomial Real

namespace Grothendieck.Harmonic

private theorem energy_off_balance (s : Array ℤ) (a b c d : ℕ) (h : a+c+1≠b+d) :
    projectionEnergy (binnedRule s) a b c d=0 := by
  let r (i : Fin 96) (u v : ℕ) := wickEnclosure (edge i.castSucc) (edge i.succ) u v 75
  have hr (i : Fin 96) (u v : ℕ) := momentEnclosure_contains i ((v:ℤ)-u) u v 75 (by decide)
  have he := sparseProjection_contains s a b c d r (by
    intro i u v
    simpa [r,momentEnclosure,binMoment,show ((v:ℤ)-u)+u-v=0 by ring] using hr i u v)
  simp [sparseProjection,h,Enclosure.Contains,Enclosure.exactValue] at he
  rw [binnedRule_energy,he,zero_pow (by decide : 2≠0)]

noncomputable def prePolynomial (p : ℚ) : ℂ[X] := C (1-(p:ℂ))*X-C (p:ℂ)*X^3

private theorem prePolynomial_eval (p : ℚ) (z : ℂ) :
    (prePolynomial p).eval z = Witness.cellCov p false z := by
  simp [prePolynomial,Witness.cellCov,Witness.signed]; ring

theorem angular_leading (p q : ℚ) (negQ : Bool) (s : Array ℤ) :
    taylorCoefficient (Row.angular p q negQ s).continuation 1 =
    (1-(p:ℂ))*(projectionEnergy (binnedRule s) 0 1 0 0:ℂ)+
    (if negQ then -(1-(q:ℂ)) else (1-(q:ℂ)))*(projectionEnergy (binnedRule s) 0 0 0 1:ℂ) := by
  let P := prePolynomial p
  let Q := if negQ then -prePolynomial q else prePolynomial q
  have hp : P.eval 0=0 := by simp [P,prePolynomial]
  have hq : Q.eval 0=0 := by cases negQ <;> simp [Q,prePolynomial]
  have he : (Row.angular p q negQ s).continuation = fun z => densityKernel (binnedRule s) (P.eval z) (Q.eval z) := by
    funext z
    cases negQ <;> simp [Row.continuation,P,Q,prePolynomial_eval,Witness.cellCov,Witness.signed]
  rw [he,densityKernel_energy_formula (binnedRule_measurable s) (binnedRule_norm s) _ _ hp hq]
  have hprod : (P*Q).coeff 1=0 := by
    rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hp0 : P.coeff 0=0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    have hq0 : Q.coeff 0=0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    simp [Finset.sum_range_succ,hp0,hq0]
  have hx := energy_off_balance s 1 0 0 0 (by decide)
  have hy := energy_off_balance s 0 0 1 0 (by decide)
  have cp : P.coeff 1=1-(p:ℂ) := by simp [P,prePolynomial,coeff_X_pow]
  have cq : Q.coeff 1=if negQ then -(1-(q:ℂ)) else (1-(q:ℂ)) := by
    cases negQ <;> simp [Q,prePolynomial,coeff_X_pow]
  have hzero := energy_off_balance s 0 0 0 0 (by decide)
  simp [Finset.sum_range_succ,hprod,cp,cq,hx,hy,hzero]
  ring

noncomputable def helperPolynomial (cs : Array ℚ) : ℂ[X] :=
  ∑ j : Fin cs.size, C (cs[j.val]:ℂ)*X^(2*j.val+1)

theorem helper_leading (cs : Array ℚ) :
    taylorCoefficient (Row.helper cs).continuation 1 = (π:ℂ)/4*(cs[0]?.getD 0:ℚ) := by
  let P := helperPolynomial cs
  have hp : P.eval 0=0 := by simp [P,helperPolynomial,Polynomial.eval_finsetSum]
  have he : (Row.helper cs).continuation = fun z => densityKernel (fun p => Cell.unitPhase p.1) (P.eval z) (X.eval z) := by
    funext z
    simp [Row.continuation,Witness.Row.continuation,P,helperPolynomial,Witness.polyCov,eval_finsetSum]
  have hc : P.coeff 1=(cs[0]?.getD 0:ℚ) := by
    simp only [P,helperPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
    by_cases h : 0<cs.size
    · rw [Finset.sum_eq_single_of_mem (⟨0,h⟩ : Fin cs.size) (Finset.mem_univ _)]
      · simp [h]
      · intro j _ hj
        have hn : j.val≠0 := by intro hf; exact hj (Fin.ext hf)
        simp [hn]
    · have hsize : cs.size=0 := by omega
      have hh : IsEmpty (Fin cs.size) := by rw [hsize]; infer_instance
      simp [h]
  rw [he,Pure.helper_taylor P X hp (by simp),Finset.sum_range_succ,Finset.sum_range_one]
  simp [Pure.scalarCoefficient,Pure.centralRatio,hc]
  ring

end Grothendieck.Harmonic
