import CoveringSystems.SavingSmooth
import CoveringSystems.SavingCases.First

namespace CoveringSystems.SavingLedger.Smooth
open DivisorModel PrimeStage RoughStage Core

theorem word_budget {r k hi H v : Nat} (rp : 0<r) (low : 28≤hi) (high : hi≤300000000) {ds : List Nat}
    (receipt : Budget r k 3 hi H v ds) : Word r k (Core.Calculated.tail H) ds v := by
  have sub:=sub_tail (H:=H) low high
  have L:=mass_mono (stencil_positive rp k) (fun j => delta_subschedule 13225 r j sub ds)
  exact Rat.le_trans receipt (Rat.mul_le_mul_of_nonneg_left L (Rat.natCast_nonneg (a:=W)))

theorem word_response {r k v target : Nat} (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) (pr : b.prime=r)
    (depth : k≤b.depth+1) (word : Word r k bs ds v) (enough : target≤1024*v) : Response b bs ds target := by
  subst r
  let gain:=b.u*(mass (Exponent.positiveLaw b.u b.depth) (fun e => scalarCost 13225 bs (extend b.prime ds e))-scalarCost 13225 bs ds)
  have L := layered_response b bs bs (List.Sublist.refl _) ds k 3 depth
  change _≤gain at L
  have M:=Rat.le_trans word (Rat.mul_le_mul_of_nonneg_left L (Rat.natCast_nonneg (a:=W)))
  have B:=Rat.mul_le_mul_of_nonneg_left M (by decide : (0:Rat)≤1024)
  have I:=Rat.natCast_le_natCast.mpr enough
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at I
  change (target:Rat)≤(A:Rat)*gain
  rw [show (A:Rat)=1024*(W:Rat) by decide +kernel,Rat.mul_assoc]; exact Rat.le_trans I B

end CoveringSystems.SavingLedger.Smooth
