module

public import Track175.TraceGram
public import Track175.LinkSums

@[expose] public section

namespace Track175.ScalarBook
open Occupation Elimination Words Gram
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def gAt (i : ℕ) := diagonal[i]?.getD 0

theorem background_matches :
    (List.range 20).all (fun i => (List.range 20).all (fun j =>
      decide (rowAt background i j = rowAt (degreeMatrix 0) i j))) = true := by decide +kernel

theorem covar_ok : squareRows 19 covariance ∧ PSD covariance :=
  ⟨by decide +kernel, multipliers_psd.2 (19,covariance) (by decide +kernel)⟩

theorem bg_ok : squareRows 21 background ∧ PSD background :=
  ⟨by decide +kernel, multipliers_psd.2 (21,background) (by decide +kernel)⟩

theorem parity_ok (l : ℕ) : squareRows 19 (parityMatrix l) ∧ PSD (parityMatrix l) := by
  rw [parityMatrix]
  split
  · exact ⟨by decide +kernel, multipliers_psd.2 (19,evenTail) (by decide +kernel)⟩
  · exact ⟨by decide +kernel, multipliers_psd.2 (19,oddTail) (by decide +kernel)⟩

noncomputable section

def diagCost (G : Form) := ∑ i ∈ Finset.range 18, (gAt i:ℝ) * G i i

end
end Track175.ScalarBook
