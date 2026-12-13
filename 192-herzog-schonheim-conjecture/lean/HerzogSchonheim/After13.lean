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

def after13R : List ℕ := [32,35,39,40,42,45,48,49,50,52,54,56,60,63,65,72,75,81,91,125,169]

def after13Plan : Plan :=
  .split [3,13]
    (.leaf [39,42,45,48,52,54,60,63,65,72,75,81,91,169])
    (.split [5,7]
      (.leaf [35,40,42,45,49,50,56,60,63,65,75,91])
      (.split [2,3]
        (.split [2,13]
          (.leaf [32,40,42,48,50,52,54,56,60,70,72,78,90,98,338])
          (.leaf [40,42,45,48,50,54,56,60,63,70,72,75,78,98,130,182]))
        (.leaf [40,42,45,50,52,56,60,63,65,70,75,78,91,98,338])))

set_option maxHeartbeats 30000000 in
theorem after13Check : after13Plan.check 13 after13R = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem after13 (W : Inside n 13 U g) (hm : ∀ i, 32 ≤ (U i).index)
    (ho : ∀ i, (U i).index ∉ ([36] : List ℕ)) : InnerPrice n U := by
  have ht : reach after13R [36] [13,2,3,5,7] 32 10 1 = true := by decide +kernel
  apply Plan.sound W _ after13Check
  intro i
  exact reach_sound (by decide : 0 < 1) ht (W.smooth ((U i).index_dvd_card.trans W.hd))
    (hm i) (ho i) (one_dvd _)

end HerzogSchonheim.Exponents.Table
