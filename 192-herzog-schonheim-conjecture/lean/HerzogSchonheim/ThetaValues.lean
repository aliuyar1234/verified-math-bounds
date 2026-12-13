module

public import HerzogSchonheim.ThetaTable

/-! # Exact prices for all four support possibilities in the lower layer -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset

def highList : List ℕ := [8,9,10,12,15,25]
def lowLists : List (List ℕ) :=
  [[12,16,18,20],[12,15,18,27],[15,20,25],[12,15,18,20]]

set_option maxHeartbeats 4000000 in
theorem high_calc : checkList highList 1 = true ∧ valueList highList 1 ≤ 11/36 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem low_calc : ∀ L ∈ lowLists, checkList L 1 = true ∧ valueList L 1 ≤ 61/360 ∧
    ∀ a ∈ L, a ∣ 30^8 ∧ ∃ b ∈ highList, b ∣ a := by
  decide +kernel

end HerzogSchonheim.Exponents
