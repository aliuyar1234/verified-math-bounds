import Dobrowolski.Nonreciprocal
import Dobrowolski.AlgebraicNumber

namespace Dobrowolski

open Polynomial

def HasNontorsionRoot (P : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, Polynomial.aeval z P = 0 ∧ z ≠ 0 ∧ ∀ k : ℕ, 0 < k → z ^ k ≠ 1

/-- The outstanding part of the polynomial statement, with the original constants. -/
def ReciprocalCase : Prop :=
  ∀ P : Polynomial ℤ, Irreducible P → P.Monic → P.coeff 0 = 1 → P = P.reverse →
    Even P.natDegree → 4 ≤ P.natDegree → HasNontorsionRoot P → Bounds P

theorem all_degrees_iff_reciprocal_case :
    (∀ P : Polynomial ℤ, Irreducible P → 2 ≤ P.natDegree → 0 < P.leadingCoeff →
      HasNontorsionRoot P → Bounds P) ↔ ReciprocalCase := by
  constructor
  · intro h P hi hm _ _ _ hd hn
    exact h P hi (by omega) (by simp [hm.leadingCoeff]) hn
  · intro h P hi hd hl hn
    rcases bounds_or_even_reciprocal hi hd hl with hb | ⟨hm,hc,hr,he,h4⟩
    · exact hb
    · exact h P hi hm hc hr he h4 hn

theorem algebraic_bounds_of_reciprocal_case (h : ReciprocalCase)
    {α : ℂ} (ha : IsIntegral ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree) (hz : α ≠ 0)
    (hnt : ∀ k : ℕ, 0 < k → α^k ≠ 1) :
    (66012 : ℝ) / 100000 * profile (minpoly ℚ α).natDegree <
      Real.log (mahlerMeasure (primitiveMinPoly α)) ∧
    1 + (66190 : ℝ) / 100000 * profile (minpoly ℚ α).natDegree <
      mahlerMeasure (primitiveMinPoly α) := by
  obtain ⟨hi,hl,hdeg,hroot⟩ := primitiveMinPoly_spec ha
  have hb := all_degrees_iff_reciprocal_case.mpr h _ hi (hdeg.symm ▸ hd) hl ⟨α,hroot,hz,hnt⟩
  simpa only [Bounds, hdeg] using hb

theorem algebraic_bounds_of_odd_degree {α : ℂ} (ha : IsIntegral ℚ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) (ho : Odd (minpoly ℚ α).natDegree) :
    (66012 : ℝ) / 100000 * profile (minpoly ℚ α).natDegree <
      Real.log (mahlerMeasure (primitiveMinPoly α)) ∧
    1 + (66190 : ℝ) / 100000 * profile (minpoly ℚ α).natDegree <
      mahlerMeasure (primitiveMinPoly α) := by
  obtain ⟨hi,hl,hdeg,_⟩ := primitiveMinPoly_spec ha
  have hb := bounds_of_odd_degree hi (hdeg.symm ▸ hd) hl (hdeg.symm ▸ ho)
  simpa only [Bounds, hdeg] using hb

end Dobrowolski
