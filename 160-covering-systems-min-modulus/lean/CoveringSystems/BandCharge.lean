import CoveringSystems.BandTotal

namespace CoveringSystems.BandSieve
open StrikeGrid DivisorModel

theorem scheduled_charge {g : Grid} (geometry : GridSound g)
    {lo hi a n s H left right price : Nat} (large : 29≤lo) (width : lo<hi)
    (positive : 0<n) (cap : a≤5000) (depth : 2≤H) (mem : (lo,hi,a,n,s)∈bands)
    {old : Nat → Nat} {k : Coefficients} (valid : CurveValid g (R4.finiteStages (lo-1) H) old)
    (side : sideCheck lo lo a n (n*lo) k=true) (q : Tariff)
    (bracketsLo : brackets g left 10000 (a*(lo-1))=true)
    (bracketsHi : brackets g right 10000 (a*(hi-1))=true)
    (startLo : endpointCheck g old left lo a q.startLo=true)
    (startHi : endpointCheck g old right hi a q.startHi=true)
    (endLo : endpointCheck g (nextCell g old k.packet) left lo a q.endLo=true)
    (endHi : endpointCheck g (nextCell g old k.packet) right hi a q.endHi=true)
    (bill : tariffCheck q lo hi n s price=true) :
    rawSum (R4.finiteStages (lo-1) H) (R4.between (lo-1) hi H)*(scale:Rat)≤(price:Rat) := by
  let pre := R4.finiteStages (lo-1) H
  let bs := R4.between (lo-1) hi H
  let flat := uniformStage lo a H (by omega) cap
  have terminal := uniform_curve geometry valid (by omega : 1<lo) cap depth side
  obtain ⟨len,sm,span⟩ := scheduled_band mem H
  have result := total_sound (price:=price) pre flat (by omega : 1<lo) width positive cap q
    (endpoint_sound valid (by omega) cap bracketsLo startLo)
    (endpoint_sound valid (by omega) cap bracketsHi startHi)
    (endpoint_sound terminal (by omega) cap bracketsLo endLo)
    (endpoint_sound terminal (by omega) cap bracketsHi endHi) bs len sm
  apply result _ _ _ bill
  · have all := R4.finiteStages_sorted hi H
    rw [R4.split_prefix (by omega : lo-1≤hi) H] at all
    exact (List.pairwise_append.mp all).2.1.imp Nat.le_of_lt
  · intro b hb
    obtain ⟨l,_,c⟩ := span b hb
    obtain ⟨p,_,he⟩ := List.mem_filterMap.mp hb
    have d : b.depth=H := by unfold Schedule.entry at he; split at he <;> cases he; rfl
    exact ⟨d,c,l⟩
  · intro b hb
    obtain ⟨l,h,c⟩ := span b hb
    obtain ⟨p,_,he⟩ := List.mem_filterMap.mp hb
    have f := (R4.entry_info he).2.2
    have eq := congrArg (·*(10000:Rat)) (f.symm.trans c)
    simp only [Rat.div_mul_cancel (by decide : (10000:Rat)≠0)] at eq
    exact ⟨by omega,by rw [(R4.entry_info he).1]; exact Rat.natCast_inj.mp eq,l,h⟩

theorem add_charge {start mid stop H x y : Nat} (left : start≤mid) (right : mid≤stop)
    (p : rawSum (R4.finiteStages start H) (R4.between start mid H)*(scale:Rat)≤(x:Rat))
    (q : rawSum (R4.finiteStages mid H) (R4.between mid stop H)*(scale:Rat)≤(y:Rat)) :
    rawSum (R4.finiteStages start H) (R4.between start stop H)*(scale:Rat)≤((x+y:Nat):Rat) := by
  have eq := R4.split_prefix (Nat.le_trans left right) H
  rw [R4.split_prefix right H,R4.split_prefix left H,List.append_assoc] at eq
  rw [← List.append_cancel_left eq,rawSum_append,← R4.split_prefix left H,Rat.natCast_add]; grind only

end CoveringSystems.BandSieve
