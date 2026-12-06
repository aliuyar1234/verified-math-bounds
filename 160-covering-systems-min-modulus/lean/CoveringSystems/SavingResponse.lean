import CoveringSystems.SavingIntegral

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage Core

theorem response_from_budget (b : PrimeStage) (base : List Nat) (bs : List PrimeStage)
    {r k limit hi H amount target : Nat} (rp : b.prime=r) (depth : k≤b.depth+1)
    (sub : (R4.between 28 hi H).Sublist bs) (bound : Budget r k limit hi H amount base)
    (enough : target≤1024*amount) : Response b bs base target := by
  subst r
  let gain := b.u*(mass (Exponent.positiveLaw b.u b.depth)
    (fun e => scalarCost 13225 bs (extend b.prime base e))-scalarCost 13225 bs base)
  have L := layered_response b (R4.between 28 hi H) bs sub base k limit depth
  change _≤gain at L
  have B := Rat.mul_le_mul_of_nonneg_left L (Rat.natCast_nonneg (a:=W))
  have total := Rat.le_trans bound B
  have hi := Rat.mul_le_mul_of_nonneg_left total (by decide : (0:Rat)≤1024)
  have n := Rat.natCast_le_natCast.mpr enough
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at n
  have eq : 1024*(W:Rat)=(A:Rat) := by decide +kernel
  change (target:Rat)≤(A:Rat)*gain; rw [← eq,Rat.mul_assoc]; exact Rat.le_trans n hi

theorem sub_tail {hi H : Nat} (lo : 28≤hi) (high : hi≤300000000) :
    (R4.between 28 hi H).Sublist (R4.between 23 300000000 H) := by
  have low := StrikeGrid.between_append (by decide : 23≤28) (by decide : 28≤300000000) H
  have upper := StrikeGrid.between_append lo high H
  rw [low,upper]
  exact (List.sublist_append_left ..).trans (List.sublist_append_right ..)

end CoveringSystems.SavingLedger.RoughStage
