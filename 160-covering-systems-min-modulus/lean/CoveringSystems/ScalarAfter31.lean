import CoveringSystems.Scalar100003

namespace CoveringSystems.StrikeGrid
open DivisorModel HeightAtoms.Middle
open Rows

set_option maxHeartbeats 0 in
private theorem firstPair : Trace r23 [(29,211),(31,388)] r31 :=
  .cons (s:=r29) (check_sound (by decide +kernel)) (.cons (check_sound (by decide +kernel)) (.nil _))

set_option maxHeartbeats 0 in
private theorem nextPair : Trace r31 [(37,589),(41,758)] r41 :=
  .cons (s:=r37) (check_sound (by decide +kernel)) (.cons (check_sound (by decide +kernel)) (.nil _))

private theorem firstTrace : Trace initial (keys 0 31) r31 := by
  rw [show keys 0 31=[(2,1),(3,1),(5,2),(7,5),(11,11),(13,16),(17,46),(19,44),(23,62),(29,211),(31,388)] by decide +kernel]
  exact partB00.append (partB01.append (partB02.append firstPair))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem finalTrace : Trace r31 (keys 31 997) r997 := by
  let ks := Rows.pairs.drop 11
  rw [show keys 31 997=ks by decide +kernel]
  exact nextPair.append (partB04.append (partB05.append (partB06.append (partB07.append (partB08.append (partB09.append (partB10.append (partB11.append (partB12.append (partB13.append (partB14.append (partB15.append (partB16.append (partB17.append (partB18.append (partB19.append (partB20.append (partB21.append (partB22.append (partB23.append (partB24.append (partB25.append (partB26.append (partB27.append (partB28.append (partB29.append (partB30.append (partB31.append (partB32.append (partB33.append (partB34.append (partB35.append (partB36.append (partB37.append (partB38.append (partB39.append (partB40.append (partB41.append (partB42)))))))))))))))))))))))))))))))))))))))

theorem scalar100003_after31 {H : Nat} (depth : 60≤H) :
    (scalarCost 13225 (R4.finiteStages 100003 H) [1]+
      creditSum (R4.finiteStages 31 H) (R4.between 31 100003 H))*(scale : Rat) ≤ 33503381830966947 := by
  let pre := R4.finiteStages 31 H
  let middle := R4.between 31 997 H
  let later := R4.between 997 100003 H
  have zero : R4.finiteStages 0 H=[] := by rfl
  have eqs (a b : Nat) (r : PrimeStage) (h : r∈R4.between a b H) : r.depth=H ∧ a<r.prime ∧ r.prime≤b ∧
      r.δ=(((R4.caps r.prime).val : Nat):Rat)/10000 := by
    obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp h
    obtain ⟨eq,_,hc⟩ := R4.entry_info he
    have d : r.depth=H := by unfold Schedule.entry at he; split at he <;> cases he; rfl
    have rng := List.mem_range'_1.mp hp
    rw [d,eq]; exact ⟨rfl,by omega,by omega,hc⟩
  have bounds {a b : Nat} (le : b≤997) (r : PrimeStage) (h : r∈R4.between a b H) :
      r.prime≤997 ∧ terms r.prime≤r.depth ∧ r.δ=(((R4.caps r.prime).val : Nat):Rat)/10000 := by
    obtain ⟨d,_,p,c⟩ := eqs a b r h
    exact ⟨by omega,by rw [d]; unfold terms; grind,c⟩
  have start := trace_valid firstTrace [] (R4.between 0 31 H) initial_valid
    (actual_keys (by decide) H) (fun r h => (bounds (by decide) r h).2)
  have ss := R4.split_prefix (by decide : 0≤31) H
  rw [zero,List.nil_append] at ss
  rw [List.nil_append,← ss] at start
  have mid := trace_bound finalTrace pre middle start (actual_keys (by decide) H) (bounds (by decide))
  have late := (HeightAtoms.MiddleBank.certified_middle depth).2
  have combined : R4.between 31 100003 H=middle++later := by
    have h := R4.split_prefix (by decide : 31≤100003) H
    rw [R4.split_prefix (by decide : 997≤100003) H,R4.split_prefix (by decide : 31≤997) H,List.append_assoc] at h
    exact (List.append_cancel_left h).symm
  have sum : rawSum pre (R4.between 31 100003 H)*(scale:Rat)≤30805617322680462 := by
    rw [combined,rawSum_append,show pre++middle=R4.finiteStages 997 H from (R4.split_prefix (by decide) H).symm]
    change rawSum pre middle*(scale:Rat)+6886028187522889≤34988458286005537 at mid
    change rawSum (R4.finiteStages 997 H) later*(scale:Rat) ≤ _ at late
    grind only
  have first := Early.eleven_prime_bound (H:=H) (by omega)
  change scalarCost 13225 pre [1]*(scale:Rat)≤_ at first
  have hd := subtracted_scalar pre (R4.between 31 100003 H) (fun r h => by
    obtain ⟨_,gt,_,cap⟩ := eqs _ _ _ h
    exact ⟨by omega,cap⟩)
  have full := Rat.mul_le_mul_of_nonneg_right hd (Rat.natCast_nonneg (a:=scale))
  rw [R4.split_prefix (by decide : 31≤100003) H]
  change (scalarCost 13225 (pre++_) [1]+creditSum pre _)*(scale:Rat) ≤ _
  grind only

end CoveringSystems.StrikeGrid
