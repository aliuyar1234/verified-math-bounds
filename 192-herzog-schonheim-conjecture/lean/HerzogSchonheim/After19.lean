module

public import HerzogSchonheim.SupportCount
public import HerzogSchonheim.Minima

/-! # The finite arithmetic for the inner estimate at 19 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table
open Finset Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n : ℕ}

def after19R : List ℕ := [40,42,45,48,49,50,54,56,57,60,63,64,70,72,75,76,81,95,105,125,133,175,361]

def after19Plan : Plan :=
  .split [2,5]
    (.leaf [40,42,45,48,50,54,56,60,64,70,72,75,76,95,98,114,722])
    (.split [3,19]
      (.leaf [42,45,48,54,57,60,63,72,75,76,81,95,133,361])
      (.leaf [42,45,48,49,54,56,60,63,70,72,75,76,95,114,133,722]))

set_option maxHeartbeats 30000000 in
theorem after19Check : after19Plan.check 19 after19R = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem after19 (W : Inside n 19 U g) (hm : ∀ i, 39 ≤ (U i).index)
    (ho : ∀ i, (U i).index ∉ ([] : List ℕ)) : InnerPrice n U := by
  have ht : reach after19R [] [19,2,3,5,7] 39 10 1 = true := by decide +kernel
  apply Plan.sound W _ after19Check
  intro i
  exact reach_sound (by decide : 0 < 1) ht (W.smooth ((U i).index_dvd_card.trans W.hd))
    (hm i) (ho i) (one_dvd _)

end HerzogSchonheim.Exponents.Table
