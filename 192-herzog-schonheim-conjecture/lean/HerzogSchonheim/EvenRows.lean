module

public import HerzogSchonheim.ActiveShort
public import HerzogSchonheim.ProjectedFactors
public import HerzogSchonheim.BandCosts
public import HerzogSchonheim.TwentyFour
public import HerzogSchonheim.SingleExtra
public import HerzogSchonheim.FamilyFourteen
public import HerzogSchonheim.FamilyTiny
public import HerzogSchonheim.FamilyTen

/-! # The short actions left in the tail -/

public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

set_option maxHeartbeats 30000000

theorem row_no24Even : GoodRow [2] [2] [16, 18, 20, 24, 28]
    [30, 32, 36, 40, 42, 48, 50, 54, 56, 70, 98] 1 := by decide +kernel

theorem row_no30Even : GoodRow [2] [2] [16, 18, 20, 30, 50]
    [24, 28, 32, 36, 40, 42, 54, 98] 1 := by decide +kernel

theorem row_yes28Even : GoodRow [2] [2] [16, 18, 20, 24]
    [28, 30, 32, 36, 40, 42, 48, 50, 54, 98] 1 := by decide +kernel

theorem row_p28Even : GoodRow [2] [2] [16, 18, 20, 24]
    [28, 30, 32, 36, 40, 42, 48, 50, 54, 98] 1 := by decide +kernel

theorem row_no24Mixed : GoodRow [6, 10] [2, 15] [18, 20, 24, 28]
    [30, 36, 40, 42, 48, 50, 54, 56, 70, 98] 1 := by decide +kernel

theorem row_no30Mixed : GoodRow [6, 10] [2, 15] [18, 20, 30, 50]
    [24, 28, 36, 40, 42, 54, 98] 1 := by decide +kernel

theorem row_yes28Mixed : GoodRow [6, 10] [2, 15] [18, 20, 24]
    [28, 30, 36, 40, 42, 48, 50, 54, 98] 1 := by decide +kernel

end HerzogSchonheim.Exponents.Family
