import CoveringSystems.LateScalar
import CoveringSystems.CensusSchedule

namespace CoveringSystems.Census
open StrikeGrid DivisorModel HeightAtoms.Middle

private theorem eqNil {xs : List PrimeStage} (h : xs.map schedulePair=[]) : xs=[] := by
  cases xs <;> simp_all

theorem single_credit {lo p a H v : Nat} (large : 29≤p)
    (cap : p≤100003) (empty : keys lo (p-1)=[]) (one : keys lo p=[(p,a)])
    (prior : lo≤p-1) (pay : (v:Rat)≤credit (R4.finiteStages (p-1) H) p a*(scale:Rat)) :
    (v:Rat)≤creditSum (R4.finiteStages lo H) (R4.between lo p H)*(scale:Rat) := by
  have E := eqNil ((actual_keys (lo:=lo) (hi:=p-1) (by omega) H).trans empty)
  have he := R4.split_prefix prior H
  rw [E,List.append_nil] at he
  rw [he] at pay
  have h := (actual_keys (lo:=lo) cap H).trans one
  generalize eq : R4.between lo p H=bs at h ⊢
  cases bs with
  | nil => simp at h
  | cons b bs =>
    obtain ⟨pair,endp⟩ := List.cons.inj h
    obtain rfl := eqNil endp
    obtain ⟨pr,c⟩ := Prod.mk.inj pair
    change b.prime=p at pr
    change (R4.caps b.prime).val=a at c
    rw [pr] at c
    simp only [creditSum,pr,c,ite_eq_left large,Rat.add_zero]
    exact pay

theorem sum_credit {start mid stop H x y : Nat} (left : start≤mid) (right : mid≤stop)
    (p : (x:Rat)≤creditSum (R4.finiteStages start H) (R4.between start mid H)*(scale:Rat))
    (q : (y:Rat)≤creditSum (R4.finiteStages mid H) (R4.between mid stop H)*(scale:Rat)) :
    ((x+y:Nat):Rat)≤creditSum (R4.finiteStages start H) (R4.between start stop H)*(scale:Rat) := by
  rw [between_append left right,creditSum_append,← R4.split_prefix left H,Rat.natCast_add,Rat.add_mul]
  grind only

end CoveringSystems.Census
