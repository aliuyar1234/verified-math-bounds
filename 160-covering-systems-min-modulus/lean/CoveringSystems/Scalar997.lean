import CoveringSystems.StrikeRows.Trace
import CoveringSystems.MomentBand

namespace CoveringSystems.StrikeGrid
open DivisorModel

private theorem listedPairs (H : Nat) (qs : List Nat) (small : ∀ p ∈ qs, p ≤ 100003) :
    ((qs.filterMap (Schedule.entry H R4.caps)).map schedulePair) =
      (qs.filter R4.listed).map (fun p => (p,(R4.caps p).val)) := by
  induction qs with
  | nil => rfl
  | cons p qs ih =>
    have eq : R4.listed p=Schedule.primeTest p := Bool.eq_iff_iff.mpr
      ((R4.initial_prime_catalogue (small p (by simp))).trans (Schedule.primeTest_spec _).symm)
    have h := ih (fun q hq => small q (by simp [hq]))
    cases hp : Schedule.primeTest p <;> simp [Schedule.entry,hp,h,schedulePair,eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pairs997 :
    ((List.range 998).filter R4.listed).map (fun p => (p,(R4.caps p).val))=Rows.pairs := by decide +kernel

theorem pairs_at_997 (H : Nat) :
    (R4.finiteStages 997 H).map schedulePair=Rows.pairs :=
  (listedPairs H (List.range 998) (fun p h => by have := List.mem_range.mp h; omega)).trans pairs997

theorem raw997 {H : Nat} (depth : 60 ≤ H) :
    rawSum [] (R4.finiteStages 997 H)*(scale : Rat) ≤ 34988458286005537 := by
  have he := pairs_at_997 H
  have hb (b : PrimeStage) (h : b ∈ R4.finiteStages 997 H) : b.prime ≤ 997 ∧ terms b.prime ≤ b.depth ∧
      b.δ=(((R4.caps b.prime).val : Nat) : Rat)/10000 := by
    obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp h
    obtain ⟨eq,_,hc⟩ := R4.entry_info he
    have hD : b.depth=H := by unfold Schedule.entry at he; split at he <;> cases he; rfl
    rw [eq,hD]; have := List.mem_range.mp hp; exact ⟨by omega,by unfold terms; grind,hc⟩
  have h := trace_bound Rows.fullTrace [] (R4.finiteStages 997 H) initial_valid he hb
  simpa only [Rows.total,initial,Rat.natCast_ofNat,Rat.add_zero] using h

private theorem raw_append (pre bs cs : List PrimeStage) :
    rawSum pre (bs++cs)=rawSum pre bs+rawSum (pre++bs) cs := by
  induction bs generalizing pre with
  | nil => simp [rawSum,Rat.zero_add]
  | cons b bs ih =>
    simp only [List.cons_append,rawSum,ih,List.append_assoc,List.nil_append,Rat.add_assoc]

private theorem below29 (pre bs : List PrimeStage) (h : ∀ b ∈ bs, b.prime < 29) :
    rawSum pre bs=0 := by
  induction bs generalizing pre with
  | nil => rfl
  | cons b bs ih =>
    rw [rawSum,ite_eq_right (Nat.not_le.mpr (h b (by simp))),ih _ (fun q hq => h q (by simp [hq])),Rat.zero_add]

private theorem next_prime {p : Nat} (hp : PrimeIndex.IsPrime p) (lo : 24 ≤ p) : 29 ≤ p := by
  by_cases hh : p<29
  · have h : (List.range' 24 5).all (fun n => !Schedule.primeTest n)=true := by decide +kernel
    have hz := List.all_eq_true.mp h p (List.mem_range'_1.mpr ⟨lo,by omega⟩)
    simp [(Schedule.primeTest_spec _).mpr hp] at hz
  · omega

/-- The excluded-divisor credit can be subtracted from this bound at every allowed depth. -/
theorem scalar997_with_credit {H : Nat} (depth : 60 ≤ H) :
    (scalarCost 13225 (R4.finiteStages 997 H) [1] +
      creditSum (R4.finiteStages 23 H) (R4.between 23 997 H)) * (scale : Rat) ≤ 36828050193287864 := by
  let pre := R4.finiteStages 23 H
  let bs := R4.between 23 997 H
  have split : R4.finiteStages 997 H=pre++bs := R4.split_prefix (by decide) H
  have first := Early.nine_prime_bound (H := H) (by omega)
  have last := raw997 depth
  rw [split,raw_append] at last
  have zero : rawSum [] pre=0 := below29 _ _ (by
    intro b hb
    obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp hb
    rw [(R4.entry_info he).1]; have := List.mem_range.mp hp; omega)
  rw [zero,Rat.zero_add,List.nil_append] at last
  have bounds (b : PrimeStage) (h : b ∈ bs) : 29 ≤ b.prime ∧ b.δ=(((R4.caps b.prime).val : Nat) : Rat)/10000 := by
    obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp h
    obtain ⟨eq,pr,hcap⟩ := R4.entry_info he
    obtain ⟨lo,_⟩ := List.mem_range'_1.mp hp
    rw [eq]; exact ⟨next_prime pr lo,hcap⟩
  have cap := Rat.mul_le_mul_of_nonneg_right (subtracted_scalar pre bs bounds) (Rat.natCast_nonneg (a := scale))
  change scalarCost 13225 pre [1]*2^54 ≤ _ at first
  rw [split]; change (scalarCost 13225 (pre++bs) [1]+creditSum pre bs)*(scale : Rat) ≤ _
  change scalarCost 13225 pre [1]*(scale : Rat) ≤ _ at first
  grind only

end CoveringSystems.StrikeGrid
