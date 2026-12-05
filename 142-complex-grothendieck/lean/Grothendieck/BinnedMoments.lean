import Grothendieck.BinnedRule
import Grothendieck.KernelEnergies

open MeasureTheory Complex

namespace Grothendieck.Harmonic

noncomputable def binMoment (i : Fin 96) (m : ℤ) (a b : ℕ) : ℝ :=
  if m+a-b=0 then wickCell (edge i.castSucc) (edge i.succ) a b else 0

noncomputable def binProjection (s : Array ℤ) (a b c d : ℕ) : ℝ :=
  ∑ i : Fin 96, ∑ j : Fin 96, ∑ k : Fin 97,
    (coefficient s i j k : ℝ) * (binMoment i (mode k) a b * binMoment j (1-mode k) c d)

private noncomputable def basis (i : Fin 96) (m : ℤ) (a b : ℕ) (z : ℂ) : ℂ :=
  cellMode (edge i.castSucc) (edge i.succ) m z * wickPolynomial z a b

private theorem basis_integral (i : Fin 96) (m : ℤ) (a b : ℕ) :
    (∫ z, basis i m a b z ∂halfGaussian ℂ) = (binMoment i m a b : ℂ) := by
  unfold basis
  rw [cellMode_wick_integral
    (by exact_mod_cast edge_nonneg i.castSucc) (by exact_mod_cast edge_increasing i)]
  split <;> simp [binMoment, *]

private noncomputable def basisTerm (s : Array ℤ) (a b c d : ℕ) (i j : Fin 96) (k : Fin 97) (p : ℂ × ℂ) :=
  (coefficient s i j k : ℂ)*(basis i (mode k) a b p.1 * basis j (1-mode k) c d p.2)

private theorem basisTerm_integrable (s : Array ℤ) (a b c d : ℕ) (i j : Fin 96) (k : Fin 97) :
    Integrable (basisTerm s a b c d i j k) standardInput :=
  ((cellMode_wick_integrable _ _ _ a b).mul_prod (cellMode_wick_integrable _ _ _ c d)).const_mul _

private theorem weighted_expand (s : Array ℤ) (a b c d : ℕ) (p : ℂ × ℂ) :
    weightedObservable (binnedRule s) a b c d p =
    ∑ i : Fin 96, ∑ j : Fin 96, ∑ k : Fin 97, basisTerm s a b c d i j k p := by
  simp only [weightedObservable,binnedRule,piece,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [basisTerm,basis]
  ring

theorem binnedRule_projection (s : Array ℤ) (a b c d : ℕ) :
    (∫ p, weightedObservable (binnedRule s) a b c d p ∂standardInput) = (binProjection s a b c d : ℂ) := by
  simp_rw [weighted_expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => basisTerm_integrable s a b c d i j k)]
  simp only [binProjection,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ratCast]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => basisTerm_integrable s a b c d i j k)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => basisTerm_integrable s a b c d i j k)]
  apply Finset.sum_congr rfl
  intro k _
  unfold basisTerm
  rw [integral_const_mul,integral_prod_mul (basis i (mode k) a b) (basis j (1-mode k) c d),
    basis_integral,basis_integral]

theorem binnedRule_energy (s : Array ℤ) (a b c d : ℕ) :
    projectionEnergy (binnedRule s) a b c d = (binProjection s a b c d)^2 := by
  rw [projectionEnergy,binnedRule_projection,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Grothendieck.Harmonic
