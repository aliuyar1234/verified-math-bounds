import MinimumOverlap.Models.Source16
import MinimumOverlap.Leaves.Leaf16
import MinimumOverlap.LeafEntries
import MinimumOverlap.LeafBounds

namespace MinimumOverlap.Certificate.Source16
open Forms
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def raw (i j : ℕ) : ℤ := GramRows.digit Leaf16.cfg.wa (Leaf16.rowAt (min i j)).entries (max i j)

def checkEntryRow (i : ℕ) := matchesRow model 43 i matrixWeight raw

theorem row0 : checkEntryRow 0 = true := by decide +kernel
theorem row1 : checkEntryRow 1 = true := by decide +kernel
theorem row2 : checkEntryRow 2 = true := by decide +kernel
theorem row3 : checkEntryRow 3 = true := by decide +kernel
theorem row4 : checkEntryRow 4 = true := by decide +kernel
theorem row5 : checkEntryRow 5 = true := by decide +kernel
theorem row6 : checkEntryRow 6 = true := by decide +kernel
theorem row7 : checkEntryRow 7 = true := by decide +kernel
theorem row8 : checkEntryRow 8 = true := by decide +kernel
theorem row9 : checkEntryRow 9 = true := by decide +kernel
theorem row10 : checkEntryRow 10 = true := by decide +kernel
theorem row11 : checkEntryRow 11 = true := by decide +kernel
theorem row12 : checkEntryRow 12 = true := by decide +kernel
theorem row13 : checkEntryRow 13 = true := by decide +kernel
theorem row14 : checkEntryRow 14 = true := by decide +kernel
theorem row15 : checkEntryRow 15 = true := by decide +kernel
theorem row16 : checkEntryRow 16 = true := by decide +kernel
theorem row17 : checkEntryRow 17 = true := by decide +kernel
theorem row18 : checkEntryRow 18 = true := by decide +kernel
theorem row19 : checkEntryRow 19 = true := by decide +kernel
theorem row20 : checkEntryRow 20 = true := by decide +kernel
theorem row21 : checkEntryRow 21 = true := by decide +kernel
theorem row22 : checkEntryRow 22 = true := by decide +kernel
theorem row23 : checkEntryRow 23 = true := by decide +kernel
theorem row24 : checkEntryRow 24 = true := by decide +kernel
theorem row25 : checkEntryRow 25 = true := by decide +kernel
theorem row26 : checkEntryRow 26 = true := by decide +kernel
theorem row27 : checkEntryRow 27 = true := by decide +kernel
theorem row28 : checkEntryRow 28 = true := by decide +kernel
theorem row29 : checkEntryRow 29 = true := by decide +kernel
theorem row30 : checkEntryRow 30 = true := by decide +kernel
theorem row31 : checkEntryRow 31 = true := by decide +kernel
theorem row32 : checkEntryRow 32 = true := by decide +kernel
theorem row33 : checkEntryRow 33 = true := by decide +kernel
theorem row34 : checkEntryRow 34 = true := by decide +kernel
theorem row35 : checkEntryRow 35 = true := by decide +kernel
theorem row36 : checkEntryRow 36 = true := by decide +kernel
theorem row37 : checkEntryRow 37 = true := by decide +kernel
theorem row38 : checkEntryRow 38 = true := by decide +kernel
theorem row39 : checkEntryRow 39 = true := by decide +kernel
theorem row40 : checkEntryRow 40 = true := by decide +kernel
theorem row41 : checkEntryRow 41 = true := by decide +kernel
theorem row42 : checkEntryRow 42 = true := by decide +kernel

theorem checkedRows : GramRows.consecutive (fun i => checkEntryRow i = true) 43 0 :=
  ⟨row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, trivial⟩

theorem checkedShape : shape model.remainder 43 = true := by decide +kernel

theorem physical_residual (x : ℕ → ℝ) : 0 ≤ value model.remainder x :=
  nonneg_of_rows model 43 matrixWeight raw Leaf16.positive_semidefinite checkedShape checkedRows x

theorem outer_bound {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Set.Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1)
    (hl : (lo:ℝ)≤firstMoment f) (hr : firstMoment f≤hi) (M : ℝ) (cap : ∀ z, correlation f z≤M) :
    (380635951724713:ℝ)/10^15 ≤ M := by
  have H := outer_model_bound model lo hi ((380635951724713:ℚ)/10^15)
    (by decide +kernel) physical_residual hf hs hb hm hl hr M cap
  norm_num at H ⊢
  exact H

end MinimumOverlap.Certificate.Source16
