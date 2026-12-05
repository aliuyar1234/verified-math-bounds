import MinimumOverlap.Models.Source7
import MinimumOverlap.Leaves.Leaf7
import MinimumOverlap.LeafEntries
import MinimumOverlap.LeafBounds

namespace MinimumOverlap.Certificate.Source7
open Forms
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def raw (i j : ℕ) : ℤ := GramRows.digit Leaf7.cfg.wa (Leaf7.rowAt (min i j)).entries (max i j)

def checkEntryRow (i : ℕ) := matchesRow model 63 i matrixWeight raw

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
theorem row43 : checkEntryRow 43 = true := by decide +kernel
theorem row44 : checkEntryRow 44 = true := by decide +kernel
theorem row45 : checkEntryRow 45 = true := by decide +kernel
theorem row46 : checkEntryRow 46 = true := by decide +kernel
theorem row47 : checkEntryRow 47 = true := by decide +kernel
theorem row48 : checkEntryRow 48 = true := by decide +kernel
theorem row49 : checkEntryRow 49 = true := by decide +kernel
theorem row50 : checkEntryRow 50 = true := by decide +kernel
theorem row51 : checkEntryRow 51 = true := by decide +kernel
theorem row52 : checkEntryRow 52 = true := by decide +kernel
theorem row53 : checkEntryRow 53 = true := by decide +kernel
theorem row54 : checkEntryRow 54 = true := by decide +kernel
theorem row55 : checkEntryRow 55 = true := by decide +kernel
theorem row56 : checkEntryRow 56 = true := by decide +kernel
theorem row57 : checkEntryRow 57 = true := by decide +kernel
theorem row58 : checkEntryRow 58 = true := by decide +kernel
theorem row59 : checkEntryRow 59 = true := by decide +kernel
theorem row60 : checkEntryRow 60 = true := by decide +kernel
theorem row61 : checkEntryRow 61 = true := by decide +kernel
theorem row62 : checkEntryRow 62 = true := by decide +kernel

theorem checkedRows : GramRows.consecutive (fun i => checkEntryRow i = true) 63 0 :=
  ⟨row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, trivial⟩

theorem checkedShape : shape model.remainder 63 = true := by decide +kernel

theorem physical_residual (x : ℕ → ℝ) : 0 ≤ value model.remainder x :=
  nonneg_of_rows model 63 matrixWeight raw Leaf7.positive_semidefinite checkedShape checkedRows x

theorem outer_bound {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Set.Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1)
    (hl : (lo:ℝ)≤firstMoment f) (hr : firstMoment f≤hi) (M : ℝ) (cap : ∀ z, correlation f z≤M) :
    (380635951724713:ℝ)/10^15 ≤ M := by
  have H := outer_model_bound model lo hi ((380635951724713:ℚ)/10^15)
    (by decide +kernel) physical_residual hf hs hb hm hl hr M cap
  norm_num at H ⊢
  exact H

end MinimumOverlap.Certificate.Source7
