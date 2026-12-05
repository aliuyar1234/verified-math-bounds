import DiffBases.GridPolynomial
import DiffBases.PrunedKernelChecks
import DiffBases.PrunedKernelParameters

namespace DiffBases.KernelGrid.Data

/-- Positivity of the normalized pruned kernel on the full physical interval. -/
theorem pruned_nonnegative {x : ℝ} (hx : |x| ≤ 132/100) : 0 ≤ pruned.value x := by
  let t := prunedIntervals[0]
  have hm : t ∈ prunedIntervals := List.getElem_mem ..
  have H := IntervalCheck.sound (List.all_eq_true.mp pruned_nodes t hm)
    (List.all_eq_true.mp pruned_parameters t hm) (x:=x)
  have he : t.left = -2640 ∧ t.right = 2640 ∧ t.level = 0 ∧ pruned.grid = 2000 := by decide
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2] at H
  norm_num only [Int.cast_neg,Int.cast_ofNat,Rat.cast_zero] at H
  exact H (by linarith) (by linarith)

end DiffBases.KernelGrid.Data
