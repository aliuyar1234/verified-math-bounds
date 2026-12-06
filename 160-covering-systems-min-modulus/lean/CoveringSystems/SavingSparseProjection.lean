import CoveringSystems.SavingMaskCutoff
import CoveringSystems.SavingPackedProfile

namespace CoveringSystems.SavingLedger.ProfileCell.Sparse
open DivisorModel Census.Summary RoughStage FarBand

/-- The third layer can reuse the second one because the true increments grow
with their layer. An unrequested direction receives only its broad price. -/
def cell (gain : Nat) (requested : Nat → Bool) (jets : Nat → Nat → Nat) : Cell :=
  ⟨gain, fun i j => if requested i then jets i (min j 1) else 0⟩

private def firstTwo (gain : Nat) (requested : Nat → Bool) (jets : Nat → Nat → Nat) : Cell :=
  ⟨gain, fun i j => if requested i && decide (j<2) then jets i j else 0⟩

private theorem fullLayers {labels width bs ds gain requested jets}
    (positive : ∀ i, i<width → 0<labels i)
    (valid : Valid labels width bs ds (firstTwo gain requested jets)) :
    Valid labels width bs ds (cell gain requested jets) := by
  refine ⟨valid.1, ?_⟩
  intro i idx j layer
  by_cases used : requested i = true
  · by_cases small : j<2
    · have h := valid.2 i idx j layer
      simpa [firstTwo, cell, used, small, Nat.min_eq_left (by omega : j≤1)] using h
    · obtain rfl : j=2 := by omega
      have h := valid.2 i idx 1 (by decide)
      have grow := delta_increasing 13225 (labels i) 1 (positive i idx) bs ds
      have lower := Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left grow (Rat.natCast_nonneg (a:=W)))
      simpa [cell, firstTwo, used] using lower
  · simp only [cell, used, Bool.false_eq_true, ite_false]
    exact Rat.mul_nonneg Rat.natCast_nonneg (delta_nonneg ..)

/-- Charge a masked state at the scheduled prime. Only its requested scalar
fields in layers zero and one occur in the numerical obligations. -/
theorem one {asks : Nat → Nat → Prop} {cut h f thresholdRate} {labels : Nat → Nat}
    {width rank a k : Nat} {b : PrimeStage} {bs : List PrimeStage} {ds : List Nat}
    {gain requested jets} (state : CutoffCounts asks cut h f ds) (reg : Regular b.prime ds)
    (ask : asks (13224/b.prime) thresholdRate)
    (big : 29≤b.prime) (depth : 60≤b.depth) (rate : b.δ=(a:Rat)/10000)
    (cap : a≤5000) (short : k≤60) (positive : ∀ i, i<width → 0<labels i)
    (idx : rank<width) (label : labels rank≤b.prime) (child : Nat → Cell)
    (children : ∀ e, e≤k → Valid labels width bs (extend b.prime ds e) (child e))
    (payment : gain ≤ natGain b.prime a h k rank (lowCount cut f)
      (highCount cut h (13224/b.prime) thresholdRate f) child)
    (prices : ∀ i, i<width → requested i=true → ∀ j, j<2 → jets i j ≤
      jetCost b.prime a h k labels (highCount cut h (13224/b.prime) thresholdRate f) child i j) :
    Valid labels width (b::bs) ds (cell gain requested jets) := by
  apply fullLayers positive
  apply ProfileCell.window b big depth rate cap short ds reg.positive (lowCount cut f)
    (highCount cut h (13224/b.prime) thresholdRate f) (fun m _ => state.encloses reg ask m)
    labels positive idx label bs child children
  · change gain ≤ _
    rw [state.length]
    exact Nat.le_trans payment (natGain_sound (by omega) cap _ _ _)
  · intro i within j layer
    rw [state.length]
    change (if requested i && decide (j<2) then jets i j else 0) ≤ _
    split
    · rename_i active
      have both := Bool.and_eq_true_iff.mp active
      exact prices i within both.1 j (of_decide_eq_true both.2)
    · exact Nat.zero_le _

/-- Rounding prices down, combining with a proved height row, and repeating
the last available virtual prime all preserve their lower bounds. -/
theorem finish {labels : Nat → Nat} {n full : Nat} {bs : List PrimeStage} {ds : List Nat} {base fine value : Cell}
    (used : 0<n) (monotone : ∀ i j, i≤j → j<full → labels i≤labels j)
    (fallback : Valid labels full bs ds base) (known : Valid labels n bs ds fine)
    (gain : value.gain ≤ max base.gain fine.gain)
    (jets : ∀ i, i<full → ∀ j, j<3 → value.jet i j ≤ max (base.jet i j) (fine.jet (min i (n-1)) j)) :
    Valid labels full bs ds value := by
  have best := combine_valid fallback (repeat_valid known used monotone)
  refine ⟨Rat.le_trans (Rat.natCast_le_natCast.mpr gain) best.1, ?_⟩
  intro i hi j hj
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (jets i hi j hj)) (best.2 i hi j hj)

end CoveringSystems.SavingLedger.ProfileCell.Sparse
