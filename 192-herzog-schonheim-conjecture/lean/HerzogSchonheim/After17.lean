module

public import HerzogSchonheim.SupportCount
public import HerzogSchonheim.Minima

/-! # The finite arithmetic for the inner estimate at 17 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table
open Finset Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n : ℕ}

def after17R : List ℕ := [35,36,40,42,45,48,49,50,51,54,56,60,63,64,68,75,81,85,119,125,289]

def after17Plan : Plan :=
  .split [3,17]
    (.leaf [36,42,45,48,51,54,60,63,68,75,81,85,119,289])
    (.split [2,3]
      (.split [2,17]
        (.leaf [36,40,42,48,50,54,56,60,64,68,70,98,102,578])
        (.leaf [36,40,42,45,48,50,54,56,60,63,70,75,98,102,170,238]))
      (.leaf [35,40,42,45,49,50,56,60,63,68,75,85,102,119,578]))

set_option maxHeartbeats 30000000 in
theorem after17Check : after17Plan.check 17 after17R = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem after17 (W : Inside n 17 U g) (hm : ∀ i, 35 ≤ (U i).index)
    (ho : ∀ i, (U i).index ∉ ([] : List ℕ)) : InnerPrice n U := by
  have ht : reach after17R [] [17,2,3,5,7] 35 10 1 = true := by decide +kernel
  apply Plan.sound W _ after17Check
  intro i
  exact reach_sound (by decide : 0 < 1) ht (W.smooth ((U i).index_dvd_card.trans W.hd))
    (hm i) (ho i) (one_dvd _)

end HerzogSchonheim.Exponents.Table
