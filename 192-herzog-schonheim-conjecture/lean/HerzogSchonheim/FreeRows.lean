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

theorem row_freeEven : GoodRow [2] [10, 16, 24, 36, 54] [18]
    [16, 20, 24, 30, 36, 54, 70] 1 := by decide +kernel

theorem row_freeMixed : GoodRow [6, 10] [10, 15, 16, 24, 36, 54] [18]
    [20, 24, 30, 36, 54, 70, 105, 112] 1 := by decide +kernel

theorem row_freeSingle : GoodRow [6] [10, 15, 16, 24, 27, 36] [18]
    [24, 30, 36, 54, 70, 105, 112, 189] 1 := by decide +kernel

theorem row_freeThree : GoodRow [3] [15, 24, 27, 30, 36] [18]
    [15, 24, 27, 36] 1 := by decide +kernel

theorem row_freeDouble : GoodRow [6, 15] [10, 15, 24, 27, 36] [18]
    [15, 24, 36, 54, 70, 189] 1 := by decide +kernel

theorem row_freeTriple : GoodRow [6, 10, 15] [10, 15, 24, 36, 54] [18]
    [15, 20, 24, 36, 54, 70] 1 := by decide +kernel

end HerzogSchonheim.Exponents.Family
