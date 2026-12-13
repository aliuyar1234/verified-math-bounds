module

public import HerzogSchonheim.SupportCount
public import HerzogSchonheim.Minima

/-! # The finite arithmetic for the inner estimate at 13 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table
open Finset Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n : ℕ}

def index27R : List ℕ := [27,30,36,39,42,45,48,63,75,105,147]

def index27Plan : Plan :=
  .leaf [27,30,36,39,42,45,48,63]

set_option maxHeartbeats 30000000 in
theorem index27Check : index27Plan.check 13 index27R = true := by decide +kernel

end HerzogSchonheim.Exponents.Table
