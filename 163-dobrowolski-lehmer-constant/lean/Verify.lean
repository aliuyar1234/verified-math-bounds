import Dobrowolski

open Dobrowolski

example (P : Polynomial ℤ) (hirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    (hpos : 0 < P.leadingCoeff)
    (hnt : ∃ z : ℂ, Polynomial.aeval z P = 0 ∧ z ≠ 0 ∧ ∀ k : ℕ, 0 < k → z ^ k ≠ 1) :
    (66012 : ℝ) / 100000 * (Real.log (Real.log P.natDegree) / Real.log P.natDegree)^3 <
      Real.log (mahlerMeasure P) :=
  Dobrowolski.dobrowolski_effective_log P hirr hdeg hpos hnt

example (P : Polynomial ℤ) (hirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    (hpos : 0 < P.leadingCoeff)
    (hnt : ∃ z : ℂ, Polynomial.aeval z P = 0 ∧ z ≠ 0 ∧ ∀ k : ℕ, 0 < k → z ^ k ≠ 1) :
    1 + (66190 : ℝ) / 100000 * (Real.log (Real.log P.natDegree) / Real.log P.natDegree)^3 <
      mahlerMeasure P :=
  Dobrowolski.dobrowolski_effective_measure P hirr hdeg hpos hnt

example (α : ℂ) (ha : IsIntegral ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree) (hz : α ≠ 0)
    (hnt : ∀ k : ℕ, 0 < k → α^k ≠ 1) :
    (66012 : ℝ) / 100000 *
      (Real.log (Real.log (minpoly ℚ α).natDegree) / Real.log (minpoly ℚ α).natDegree)^3 <
      Real.log (mahlerMeasure (primitiveMinPoly α)) :=
  Dobrowolski.dobrowolski_effective_algebraic_number α ha hd hz hnt

#print axioms Dobrowolski.dobrowolski_effective_log
#print axioms Dobrowolski.dobrowolski_effective_measure
#print axioms Dobrowolski.dobrowolski_effective_algebraic_number
