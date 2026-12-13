module

public import HerzogSchonheim.SupportCount
public import HerzogSchonheim.Minima

/-! # The finite arithmetic for the inner estimate at 23 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table
open Finset Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n : ℕ}

def after23R : List ℕ := [48,49,50,54,56,60,63,64,69,70,72,75,80,81,84,90,92,105,115,125,135,161,175,529]

def after23Plan : Plan :=
  .split [2,7]
    (.leaf [48,49,50,54,56,60,63,64,70,72,80,84,90,92,105,138,161,1058])
    (.leaf [48,50,54,60,63,69,70,72,75,80,81,84,90,92,105,115,147,161,529])

set_option maxHeartbeats 30000000 in
theorem after23Check : after23Plan.check 23 after23R = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem after23 (W : Inside n 23 U g) (hm : ∀ i, 47 ≤ (U i).index)
    (ho : ∀ i, (U i).index ∉ ([] : List ℕ)) : InnerPrice n U := by
  have ht : reach after23R [] [23,2,3,5,7] 47 10 1 = true := by decide +kernel
  apply Plan.sound W _ after23Check
  intro i
  exact reach_sound (by decide : 0 < 1) ht (W.smooth ((U i).index_dvd_card.trans W.hd))
    (hm i) (ho i) (one_dvd _)

end HerzogSchonheim.Exponents.Table
