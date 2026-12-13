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

def index30R : List ℕ := [30,35,39,42,45,48,49,50,52,54,56,63,64,65,72,75,80,81,91,125,169]

def index30Plan : Plan :=
  .split [5,7]
    (.leaf [30,35,42,45,49,50,56,63,65,80,91])
    (.split [3]
      (.leaf [30,39,42,45,48,54,63,72,81])
      (.split [3,13]
        (.leaf [30,39,42,45,48,52,54,63,65,72,91,169])
        (.split [2,3]
          (.split [2,13]
            (.leaf [30,42,48,50,52,54,56,64,70,72,78,80,98,338])
            (.leaf [30,42,45,48,50,54,56,63,70,72,78,80,98,130,182]))
          (.leaf [30,42,45,50,52,56,63,65,70,78,80,91,98,338]))))

set_option maxHeartbeats 30000000 in
theorem index30Check : index30Plan.check 13 index30R = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem index30 (W : Inside n 13 U g) (hm : ∀ i, 30 ≤ (U i).index)
    (ho : ∀ i, (U i).index ∉ ([32,36,40] : List ℕ)) : InnerPrice n U := by
  have ht : reach index30R [32,36,40] [13,2,3,5,7] 30 10 1 = true := by decide +kernel
  apply Plan.sound W _ index30Check
  intro i
  exact reach_sound (by decide : 0 < 1) ht (W.smooth ((U i).index_dvd_card.trans W.hd))
    (hm i) (ho i) (one_dvd _)

end HerzogSchonheim.Exponents.Table
