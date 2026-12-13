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

theorem row_n24 : GoodRow [6, 15] [3, 10] [15, 18, 24]
    [21, 30, 36, 45, 48, 54, 70] 1 := by decide +kernel

theorem row_n30 : GoodRow [6, 15] [3, 10] [15, 18, 30]
    [21, 24, 36, 45, 54, 70, 75] 1 := by decide +kernel

theorem row_n15 : GoodRow [3] [3] [15, 18]
    [21, 24, 27, 30, 36, 45] 1 := by decide +kernel

theorem row_mix15 : GoodRow [6, 10, 15] [6, 10, 15] [15, 18]
    [20, 24, 30, 36, 42, 45, 54, 70] 1 := by decide +kernel

end HerzogSchonheim.Exponents.Family
