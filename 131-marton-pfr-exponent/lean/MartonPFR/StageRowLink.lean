import MartonPFR.KLCyclicWitness

open Convexity
open scoped Classical

namespace MartonPFR.Certificate

structure StageRowLink where
  index : Nat
  factor : Nat

def StageRowLink.check (v : StageRowLink) (rows : Array SparseRow) (width : Nat) (terms : SparseRow) : Bool :=
  decide (0 < v.factor ∧ v.index < rows.size) &&
  let r := rows[v.index]?.getD []
  r.all (fun p => p.1 < width) && sameRow (scaledRow v.factor r) terms

theorem StageRowLink.holds (v : StageRowLink) {cols rows : Array SparseRow} {terms : SparseRow}
    (ht : isTranspose cols rows = true) (hv : v.check rows cols.size terms = true) (x : Nat → ℝ)
    (h : 0 ≤ sparseValue terms x) :
    0 ≤ evaluate cols (fun j => x j) v.index := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨hp,hi⟩,bounds,eqn⟩ := hv
  simp only [Array.getElem?_eq_getElem hi,Option.getD_some] at bounds eqn
  have H := row_nonnegative_of_match hp eqn x h
  rw [evaluate_sparse ht _ (⟨v.index,hi⟩ : Fin rows.size)]
  change 0 ≤ sparseValue rows[v.index] _
  convert H using 1
  unfold sparseValue
  congr 1
  apply List.map_congr_left
  intro p h
  have hlt : p.1 < cols.size := of_decide_eq_true (List.all_eq_true.mp bounds p h)
  simp [padded,hlt]

end MartonPFR.Certificate
