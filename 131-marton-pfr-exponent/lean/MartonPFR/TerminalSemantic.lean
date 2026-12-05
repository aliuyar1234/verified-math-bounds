import MartonPFR.TerminalCoordinates

open Convexity
open scoped Classical

namespace MartonPFR.Certificate.Klstep28

noncomputable section

set_option maxRecDepth 8192

variable {G : Type} [Fintype G] [AddCommGroup G]

local instance : NeZero columns.size := ⟨by decide +kernel⟩

def lawValuation (P : StdSimplex ℝ G) (j : Fin columns.size) : ℝ :=
  (coordinateTable[j.val]?.getD KLCoordinate.objective).value P

theorem lawObjective (P : StdSimplex ℝ G) : lawValuation P 0 = optimum P := by
  change (coordinateTable[0]?.getD KLCoordinate.objective).value P = _
  rw [objectiveEntry]
  rfl

theorem lawDistance (P : StdSimplex ℝ G) : lawValuation P 1 = ruzsaDistance P P := by
  change (coordinateTable[1]?.getD KLCoordinate.objective).value P = _
  rw [distanceEntry]
  rfl

theorem lawPositiveRows (P : StdSimplex ℝ G) (i : Fin positiveRows.size) :
    0 ≤ evaluate columns (lawValuation P) positiveRows[i] := by
  unfold evaluate
  apply Finset.sum_nonneg
  intro j _
  obtain ⟨hn,h⟩ := positiveEntry i j
  by_cases hz : coefficient positiveRows[i] columns[j] = 0
  · change 0 ≤ ((coefficient positiveRows[i] columns[j] : Int) : ℝ) * lawValuation P j
    rw [hz,Int.cast_zero,zero_mul]
  · exact mul_nonneg (by exact_mod_cast hn) (KLCoordinate.nonnegative P _ (h hz))

theorem law_terminal_bound (P : StdSimplex ℝ G)
    (h : ∀ i, 0 < i → i < weights.size → (∀ j : Fin positiveRows.size, positiveRows[j] ≠ i) →
      0 ≤ evaluate columns (lawValuation P) i) : optimum P ≤ klExponent * ruzsaDistance P P := by
  rw [← lawObjective, ← lawDistance]
  apply terminal_bound _ (by rw [lawDistance]; exact ruzsaDistance_nonneg _ _)
  intro i hi hsize
  by_cases hm : ∃ j : Fin positiveRows.size, positiveRows[j] = i
  · obtain ⟨j,he⟩ := hm
    exact he ▸ lawPositiveRows P j
  · exact h i hi hsize (by simpa only [not_exists] using hm)

end
end MartonPFR.Certificate.Klstep28
