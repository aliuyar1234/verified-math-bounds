module

public import HerzogSchonheim.SupportCount
public import HerzogSchonheim.Minima

/-! # The finite arithmetic for the inner estimate at 11 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table
open Finset Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n : ℕ}

def after11R : List ℕ := [24,25,33,35,36,44,45,49,54,55,56,60,63,64,77,80,81,84,121]

def after11Plan : Plan :=
  .split [7,11]
    (.leaf [33,35,44,49,55,56,63,77,84,121])
    (.split [5,7]
      (.leaf [25,35,45,55,56,60,63,80,84,98,147,154,231])
      (.split [3]
        (.leaf [24,33,36,45,54,63,75,81,105,147])
        (.split [5,11]
          (.leaf [33,44,45,50,55,60,70,75,80,105,242])
          (.split [3,11]
            (.leaf [24,33,36,44,45,54,63,75,105,147,242])
            (.split [2,11]
              (.leaf [24,36,44,50,54,56,64,66,70,80,98,242])
              (.split [3,5]
                (.leaf [24,36,45,50,54,63,66,70,75,80,105,110,147])
                (.leaf [24,36,50,54,56,63,66,70,80,98,105,110,147,154])))))))

set_option maxHeartbeats 30000000 in
theorem after11Check : after11Plan.check 11 after11R = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem after11 (W : Inside n 11 U g) (hm : ∀ i, 23 ≤ (U i).index)
    (ho : ∀ i, (U i).index ∉ ([27,28,30,32,40,42] : List ℕ)) : InnerPrice n U := by
  have ht : reach after11R [27,28,30,32,40,42] [11,2,3,5,7] 23 10 1 = true := by decide +kernel
  apply Plan.sound W _ after11Check
  intro i
  exact reach_sound (by decide : 0 < 1) ht (W.smooth ((U i).index_dvd_card.trans W.hd))
    (hm i) (ho i) (one_dvd _)

end HerzogSchonheim.Exponents.Table
