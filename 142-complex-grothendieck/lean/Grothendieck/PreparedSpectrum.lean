import Grothendieck.EnergyGrid
import Grothendieck.HarmonicWitness
import Grothendieck.PureTail

open Polynomial Finset
open scoped Polynomial

namespace Grothendieck.Harmonic

noncomputable def rationalPre (p : ℚ) (neg : Bool) : ℚ[X] :=
  let v : ℚ[X] := C (1-p)*X-C p*X^3
  if neg then -v else v

noncomputable def preCoefficient (p q : ℚ) (neg : Bool) (n D E : ℕ) : ℚ :=
  ((rationalPre p false)^D*(rationalPre q neg)^E).coeff n

private theorem pre_eval (p : ℚ) (neg : Bool) (z : ℂ) :
    ((rationalPre p neg).map (Rat.castHom ℂ)).eval z=Witness.cellCov p neg z := by
  cases neg <;> simp [rationalPre,Witness.cellCov,Witness.signed] <;> ring

private theorem pre_zero (p : ℚ) (neg : Bool) : (rationalPre p neg).coeff 0=0 := by
  cases neg <;> simp [rationalPre,coeff_X_pow]

theorem preCoefficient_zero (p q : ℚ) (neg : Bool) {n D E : ℕ} (h : n<D+E) :
    preCoefficient p q neg n D E=0 := by
  have hp := X_dvd_iff.mpr (pre_zero p false)
  have hq := X_dvd_iff.mpr (pre_zero q neg)
  have hd : X^(D+E) ∣ (rationalPre p false)^D*(rationalPre q neg)^E := by
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hp D) (pow_dvd_pow_of_dvd hq E)
  exact X_pow_dvd_iff.mp hd n h

theorem angular_taylor_spectrum (s : Array ℤ) (p q : ℚ) (neg : Bool) (n : ℕ) :
    taylorCoefficient (Row.angular p q neg s).continuation n =
    ((∑ D∈range (n+1), ∑ E∈range (n+1), (preCoefficient p q neg n D E:ℝ)*
       (∑ k : Fin 97, oneMode s k D E):ℝ):ℂ) := by
  let P := (rationalPre p false).map (Rat.castHom ℂ)
  let Q := (rationalPre q neg).map (Rat.castHom ℂ)
  have he : (Row.angular p q neg s).continuation=fun z => densityKernel (binnedRule s) (P.eval z) (Q.eval z) := by
    funext z; simp only [Row.continuation,P,Q,pre_eval]
  have z (r : ℚ) (b : Bool) : ((rationalPre r b).map (Rat.castHom ℂ)).eval 0=0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_map,pre_zero,map_zero]
  rw [he,densityKernel_energy_formula (binnedRule_measurable s) (binnedRule_norm s) _ _ (z ..) (z ..)]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ratCast]
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro E _
  have hp : (P^D*Q^E).coeff n=(preCoefficient p q neg n D E:ℂ) := by
    simp only [P,Q,preCoefficient,← Polynomial.map_pow,← Polynomial.map_mul,coeff_map,Rat.coe_castHom]
  rw [hp]
  congr 1
  have h := congrArg Complex.ofReal (spectral_row s D E)
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast] using h

end Grothendieck.Harmonic
