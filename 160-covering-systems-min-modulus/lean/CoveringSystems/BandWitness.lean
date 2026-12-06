import CoveringSystems.BandSideConditions
import CoveringSystems.BandSchedule
import CoveringSystems.BandRaw

namespace CoveringSystems.BandSieve
open StrikeGrid DivisorModel HeightAtoms

private theorem castPrimeSum (bs : List PrimeStage) :
    (primeValues bs).sum = (((bs.map PrimeStage.prime).sum : Nat):Rat) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (b.prime:Rat)+(primeValues bs).sum=↑(b.prime+(bs.map PrimeStage.prime).sum)
    rw [Rat.natCast_add,ih]

theorem scheduled_curve {g : Grid} (geometry : GridSound g)
    {lo hi a n s H : Nat} (order : lo-1≤hi) (depth : 2≤H)
    (mem : (lo,hi,a,n,s)∈bands) {old new : Nat → Nat} {k : Coefficients}
    (valid : CurveValid g (R4.finiteStages (lo-1) H) old)
    (side : sideCheck lo hi a n s k=true)
    (cells : cellCheck g old new k 0 g.size=true) :
    CurveValid g (R4.finiteStages hi H) new := by
  let bs := R4.between (lo-1) hi H
  obtain ⟨len,sm,span⟩ := scheduled_band mem H
  have packet := packet_sound bs lo hi a n s k len ((castPrimeSum bs).trans (congrArg (fun t : Nat => (t:Rat)) sm))
    (by
      intro b hb
      obtain ⟨l,h,cap⟩ := span b hb
      obtain ⟨p,_,he⟩ := List.mem_filterMap.mp hb
      have bd : b.depth=H := by unfold Schedule.entry at he; split at he <;> cases he; rfl
      exact ⟨Rat.natCast_le_natCast.mpr l,Rat.natCast_le_natCast.mpr h,cap,bd ▸ depth⟩) side
  have step := nextCurve_sound geometry valid packet
  rw [R4.split_prefix order H]
  intro i bound
  exact Rat.le_trans (step i bound) (Rat.natCast_le_natCast.mpr (of_decide_eq_true
    (List.all_eq_true.mp cells i (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))))

def uniformStage (lo a H : Nat) (large : 1<lo) (cap : a≤5000) : PrimeStage :=
  ⟨lo,large,H,(a:Rat)/10000,by
    exact Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel : (0:Rat)≤(10000:Rat)⁻¹),by
    have := Rat.natCast_le_natCast.mpr cap
    change 2*((a:Rat)*(10000:Rat)⁻¹)≤1
    rw [show (10000:Rat)⁻¹=(1/10000:Rat) by decide +kernel]; grind only⟩

theorem uniform_curve {g : Grid} (geometry : GridSound g)
    {lo a n H : Nat} {pre : List PrimeStage} {old : Nat → Nat} {k : Coefficients}
    (valid : CurveValid g pre old) (large : 1<lo) (cap : a≤5000) (depth : 2≤H)
    (side : sideCheck lo lo a n (n*lo) k=true) :
    CurveValid g (pre++List.replicate n (uniformStage lo a H large cap)) (nextCell g old k.packet) := by
  let b := uniformStage lo a H large cap
  let bs := List.replicate n b
  have sum : (primeValues bs).sum=((n*lo:Nat):Rat) := by
    rw [castPrimeSum]; congr 1
    simp [bs,b,uniformStage,List.map_replicate,List.sum_replicate_nat]
  apply nextCurve_sound geometry valid (packet_sound _ lo lo a n (n*lo) k (List.length_replicate ..) sum _ side)
  intro v hv
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hv
  exact ⟨Rat.le_refl,Rat.le_refl,rfl,depth⟩

end CoveringSystems.BandSieve
