import MartonPFR.TerminalShannonRows
import MartonPFR.TerminalCoarseRows
import MartonPFR.Marton

open Convexity
open scoped Pointwise

namespace MartonPFR.Certificate.Klstep28

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def LinkedRow (i : Nat) : Prop :=
  (∃ j : Fin positiveRows.size, positiveRows[j] = i) ∨
    (∃ j : Fin coarseEntries.size, coarseEntries[j].row = i) ∨
    (∃ j : Fin shannonEntries.size, shannonEntries[j].row = i)

instance (i : Nat) : Decidable (LinkedRow i) := by unfold LinkedRow; infer_instance

def remainingRows : Finset Nat := ((Finset.range weights.size).erase 0).filter (fun i => ¬ LinkedRow i)

theorem remainingRows_card : remainingRows.card = 250 := by decide +kernel

theorem linkedRow_nonnegative {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (P : StdSimplex ℝ G) {i : Nat} (hi : LinkedRow i) : 0 ≤ evaluate columns (lawValuation P) i := by
  rcases hi with ⟨j,h⟩ | ⟨j,h⟩ | ⟨j,h⟩
  · exact h ▸ lawPositiveRows P j
  · exact h ▸ lawCoarseRows P j
  · exact h ▸ lawShannonRows P j

theorem optimum_of_remaining_rows {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (P : StdSimplex ℝ G) (h : ∀ i ∈ remainingRows, 0 ≤ evaluate columns (lawValuation P) i) :
    optimum P ≤ klExponent * ruzsaDistance P P := by
  apply law_terminal_bound
  intro i hi hsize _
  by_cases hk : LinkedRow i
  · exact linkedRow_nonnegative P hk
  · apply h
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi.ne', Finset.mem_range.mpr hsize⟩, hk⟩

theorem covering_of_remaining_rows (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty)
    (h : ∀ (P : StdSimplex ℝ (Fin n → ZMod 2)) i, i ∈ remainingRows → 0 ≤ evaluate columns (lawValuation P) i) :
    ∃ (H : AddSubgroup (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧ A ⊆ T + points H ∧
        (T.card : ℝ) ≤ 2 * (((A + A).card : ℝ) / A.card) ^ coveringExponent := by
  apply covering_below_five_of_kl n _ A hA
  exact (klBound_iff_optimum _).2 (fun P => optimum_of_remaining_rows P (h P))

end MartonPFR.Certificate.Klstep28
