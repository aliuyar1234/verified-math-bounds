import CoveringSystems.SavingBroadState

namespace CoveringSystems.SavingLedger.Broad
open FarBand

/-- Move a checked row to fewer height intervals. Each new increment uses an
existing height. Each new saving uses the minimum over its entire interval. -/
theorem coarsen {fine coarse : Grid} {bs p old new}
    (sorted : fine.sorted) (located : fine.located) (valid : Valid fine bs p old)
    (index : Nat → Nat)
    (height : ∀ i, i ≤ coarse.size →
      index i ≤ fine.size ∧ fine.low (index i) = coarse.low i)
    (jets : ∀ i, i ≤ coarse.size → ∀ j, j < 3 → new.jet j i ≤ old.jet j (index i))
    (gains : ∀ i, i < coarse.size →
      new.gains i ≤ fine.rangeMin old.gains (coarse.low i) (coarse.low (i+1)-1)) :
    Valid coarse bs p new := by
  constructor
  · intro i ds interval reg
    obtain ⟨idx, left, right⟩ := interval
    have le := fine.range_le sorted located old.gains left (Nat.le_sub_one_of_lt right)
    exact Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.le_trans (gains i idx) le))
      (gain_lookup valid.1 ds reg)
  · intro j layer i within r large ds reg lower
    obtain ⟨idx, eq⟩ := height i within
    have step := valid.2 j layer (index i) idx r large ds reg (eq ▸ lower)
    rw [eq] at step
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (jets i within j layer)) Rat.natCast_nonneg) step

end CoveringSystems.SavingLedger.Broad
