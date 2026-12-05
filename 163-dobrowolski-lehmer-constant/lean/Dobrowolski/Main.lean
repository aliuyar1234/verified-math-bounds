import Dobrowolski.ReciprocalDescent
import Dobrowolski.Tail
import Dobrowolski.Certificates.Middle.Complete
import Dobrowolski.Certificates.OrdinaryBank
import Dobrowolski.Certificates.Low

namespace Dobrowolski

open Finset Polynomial Real OrbitDescent Certificates

/-- Each antecedent refers to one of the explicit finite cells and to
the logarithmic measure of the actual descended reciprocal polynomial. -/
def LowWitnessCase : Prop :=
  ∀ z : K, IsIntegral ℤ z → z≠0 → (∀ n : ℕ, 0 < n → z^n≠1) → IsConjRoot ℚ z⁻¹ z →
    PowerSeparated (minpoly ℤ z) → 2 ≤ (minpoly ℤ z).natDegree →
    ∀ c ∈ lowCells, log ((minpoly ℤ z).natDegree:ℝ) ∈ Set.Icc (c.a:ℝ) (c.b:ℝ) →
      (c.intercept:ℝ)-c.slope*log (minpoly ℤ z).natDegree ≤ log (mahlerMeasure (minpoly ℤ z))

/-- The outstanding bounds only involve descended polynomials in this open interval. -/
def MiddleDegreeCase : Prop :=
  ∀ z : K, IsIntegral ℤ z → z≠0 → (∀ n : ℕ, 0 < n → z^n≠1) → IsConjRoot ℚ z⁻¹ z →
    PowerSeparated (minpoly ℤ z) → 2 ≤ (minpoly ℤ z).natDegree →
    17/4 < log (minpoly ℤ z).natDegree → log (minpoly ℤ z).natDegree < 27 →
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z)

/-- The fourteen ordinary finite certificates and the prime tail leave
only the interval between their two ranges. -/
theorem separated_bounds_outside_middle {z : K} (hz : IsIntegral ℤ z) (hz₀ : z≠0)
    (hs : PowerSeparated (minpoly ℤ z)) (hd : 2 ≤ (minpoly ℤ z).natDegree)
    (hx : log (minpoly ℤ z).natDegree ≤ 17/4 ∨ 27 ≤ log (minpoly ℤ z).natDegree) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) := by
  by_cases hu : 80 ≤ log (minpoly ℤ z).natDegree
  · have hh := PrimeCounting.separated_bounds_from_eighty hz hz₀ hs hu
    dsimp only
    rw [majorant,ite_eq_right (by linarith : ¬log (minpoly ℤ z).natDegree < 3)]
    exact hh
  · exact ordinary_cells hz hz₀ hs hd (hx.imp_right fun h => ⟨h,le_of_not_ge hu⟩)

/-- Transfer the open middle interval of separated degrees to the original polynomial. -/
theorem reciprocal_case_of_middle_degrees (h : MiddleDegreeCase) : ReciprocalCase := by
  intro P hi hm _ hr _ hd hnt
  obtain ⟨z,hz,hz₀,hn,hinv,hs,hM,hdz,hdzP⟩ := descend_reciprocal hi hm hr hnt
  let Q := minpoly ℤ z
  let d := Q.natDegree
  have hb : (66012:ℝ)/100000*majorant d < log (mahlerMeasure Q) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure Q := by
    by_cases hout : log d ≤ 17/4 ∨ 27 ≤ log d
    · exact separated_bounds_outside_middle hz hz₀ hs hdz hout
    · push Not at hout
      exact h z hz hz₀ hn hinv hs hdz hout.1 hout.2
  have hp := (profile_le_majorant (by omega : 2 ≤ P.natDegree)).trans (majorant_antitone hdz hdzP)
  change mahlerMeasure Q = mahlerMeasure P at hM
  obtain ⟨hlog,hmeasure⟩ := hb
  change _ < log (mahlerMeasure Q) at hlog
  rw [hM] at hlog hmeasure
  change _ < _ ∧ _ < _
  change profile P.natDegree ≤ majorant d at hp
  constructor <;> linarith

/-- The exact rational affine lines determine both bounds throughout the middle interval. -/
theorem reciprocal_case_of_low_witnesses (h : LowWitnessCase) : ReciprocalCase := by
  apply reciprocal_case_of_middle_degrees
  intro z hz hz₀ hn hinv hs hd hl hu
  have hh := low_bounds_of_affine_witnesses (d := (minpoly ℤ z).natDegree)
    (L := log (mahlerMeasure (minpoly ℤ z))) hd (by linarith) (by linarith)
    (h z hz hz₀ hn hinv hs hd)
  have hpos := zero_lt_one.trans_le (one_le_measure (minpoly.ne_zero hz))
  rwa [exp_log hpos] at hh

/-- Both polynomial headlines and the algebraic-number headline now
follow from the same statement restricted to the explicit low cells. -/
theorem polynomial_bounds_of_low_witnesses (h : LowWitnessCase) {P : Polynomial ℤ}
    (hi : Irreducible P) (hd : 2 ≤ P.natDegree) (hl : 0<P.leadingCoeff)
    (hnt : HasNontorsionRoot P) : Bounds P :=
  all_degrees_iff_reciprocal_case.mpr (reciprocal_case_of_low_witnesses h) P hi hd hl hnt

theorem algebraic_number_bounds_of_low_witnesses (h : LowWitnessCase) {α : ℂ}
    (ha : IsIntegral ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree) (hz : α≠0)
    (hnt : ∀ n : ℕ, 0 < n → α^n≠1) :
    (66012:ℝ)/100000*profile (minpoly ℚ α).natDegree < log (mahlerMeasure (primitiveMinPoly α)) ∧
    1+(66190:ℝ)/100000*profile (minpoly ℚ α).natDegree < mahlerMeasure (primitiveMinPoly α) :=
  algebraic_bounds_of_reciprocal_case (reciprocal_case_of_low_witnesses h) ha hd hz hnt

/-- All reduced degrees are now covered by the finite certificates and prime tail. -/
theorem effective_reciprocal_case : ReciprocalCase := by
  apply reciprocal_case_of_middle_degrees
  intro z hi hz hn hr hs _ hl hu
  exact Middle.middle_bounds hi hz hn hr hs ⟨hl.le,hu.le⟩

/-- The strict all-degree logarithmic Mahler-measure inequality. -/
theorem dobrowolski_effective_log (P : Polynomial ℤ) (hirr : Irreducible P)
    (hdeg : 2 ≤ P.natDegree) (hpos : 0 < P.leadingCoeff) (hnt : HasNontorsionRoot P) :
    (66012:ℝ)/100000*profile P.natDegree < log (mahlerMeasure P) :=
  (all_degrees_iff_reciprocal_case.mpr effective_reciprocal_case P hirr hdeg hpos hnt).1

/-- The strict all-degree inequality for the measure itself. -/
theorem dobrowolski_effective_measure (P : Polynomial ℤ) (hirr : Irreducible P)
    (hdeg : 2 ≤ P.natDegree) (hpos : 0 < P.leadingCoeff) (hnt : HasNontorsionRoot P) :
    1+(66190:ℝ)/100000*profile P.natDegree < mahlerMeasure P :=
  (all_degrees_iff_reciprocal_case.mpr effective_reciprocal_case P hirr hdeg hpos hnt).2

/-- The logarithmic inequality for the primitive integral polynomial of an algebraic number. -/
theorem dobrowolski_effective_algebraic_number (α : ℂ) (ha : IsIntegral ℚ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) (hz : α≠0) (hnt : ∀ k : ℕ, 0<k → α^k≠1) :
    (66012:ℝ)/100000*profile (minpoly ℚ α).natDegree < log (mahlerMeasure (primitiveMinPoly α)) :=
  (algebraic_bounds_of_reciprocal_case effective_reciprocal_case ha hd hz hnt).1

end Dobrowolski
