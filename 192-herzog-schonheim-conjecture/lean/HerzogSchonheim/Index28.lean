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

def index28R : List ℕ := [28,35,39,42,45,48,49,50,52,54,60,63,64,65,72,75,80,81,91,125,169]

def index28Plan : Plan :=
  .split [3,13]
    (.leaf [39,42,45,48,52,54,60,63,65,72,75,81,91,169])
    (.split [5,7]
      (.leaf [28,35,42,45,49,50,60,63,65,75,80,91])
      (.split [2,7]
        (.split [2,5]
          (.leaf [28,42,48,50,52,54,60,64,72,78,80,90,338])
          (.leaf [28,42,48,52,54,60,63,72,78,90,91,338]))
        (.leaf [42,45,48,50,52,54,60,63,65,70,72,75,78,80,91,338])))

set_option maxHeartbeats 30000000 in
theorem index28Check : index28Plan.check 13 index28R = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem index28 (W : Inside n 13 U g) (hm : ∀ i, 28 ≤ (U i).index)
    (ho : ∀ i, (U i).index ∉ ([30,32,36,40] : List ℕ)) : InnerPrice n U := by
  have ht : reach index28R [30,32,36,40] [13,2,3,5,7] 28 10 1 = true := by decide +kernel
  apply Plan.sound W _ index28Check
  intro i
  exact reach_sound (by decide : 0 < 1) ht (W.smooth ((U i).index_dvd_card.trans W.hd))
    (hm i) (ho i) (one_dvd _)

end HerzogSchonheim.Exponents.Table
