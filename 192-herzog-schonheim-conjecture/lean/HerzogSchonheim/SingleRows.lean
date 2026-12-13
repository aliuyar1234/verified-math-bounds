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

theorem row_s2124 : GoodRow [6] [2, 3] [18, 24, 28]
    [21, 30, 36, 48, 54, 56, 70, 98] 1 := by decide +kernel

theorem row_s2130 : GoodRow [6] [2, 3] [18, 30, 28]
    [21, 24, 36, 54, 56, 70, 98] 1 := by decide +kernel

theorem row_s2824 : GoodRow [6] [2, 3] [18, 24, 21]
    [28, 30, 36, 42, 48, 54, 63, 98, 147] 1 := by decide +kernel

theorem row_s2830 : GoodRow [6] [2, 3] [18, 30, 21]
    [24, 28, 36, 42, 54, 63, 98, 147] 1 := by decide +kernel

theorem row_sboth24 : GoodRow [6] [2, 3] [18, 24]
    [21, 28, 30, 36, 48, 54, 98] 1 := by decide +kernel

theorem row_sboth30 : GoodRow [6] [2, 3] [18, 30]
    [21, 24, 28, 36, 54, 98] 1 := by decide +kernel

theorem row_sneither24 : GoodRow [6] [2, 3] [18, 24, 21, 28]
    [30, 36, 42, 48, 54, 56, 63, 70, 98, 147] 1 := by decide +kernel

theorem row_sneither30 : GoodRow [6] [2, 3] [18, 30, 21, 28]
    [24, 36, 42, 54, 56, 63, 70, 98, 147] 1 := by decide +kernel

end HerzogSchonheim.Exponents.Family
