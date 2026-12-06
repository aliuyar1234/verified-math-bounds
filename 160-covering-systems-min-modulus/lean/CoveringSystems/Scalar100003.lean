import CoveringSystems.MiddleBank.Trace
import CoveringSystems.InitialBank.Certified
import CoveringSystems.Mean997

namespace CoveringSystems.HeightAtoms.MiddleBank
open DivisorModel Middle

private theorem start_good : Good geom first.cells [] := by
  have data : (List.range geom.size).all (fun i => (i==0 || first.cells i==0))=true := by decide +kernel
  intro i hi
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp data i (List.mem_range.mpr hi)) with zero|empty
  · have eq := beq_iff_eq.mp zero; subst i; decide +kernel
  · rw [beq_iff_eq.mp empty]
    have hn := Rat.natCast_nonneg (a:=geom.height i)
    unfold probability; change 0 ≤ _*flag _
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hn) (by unfold flag; split <;> decide)

theorem certified_middle {H : Nat} (depth : 60≤H) :
    let pre := R4.finiteStages 997 H
    let bs := R4.between 997 100003 H
    Good geom terminal.cells bs ∧
      StrikeGrid.rawSum pre bs*(FixedLaw.scale : Rat) ≤ 2703187224197814 := by
  let pre := R4.finiteStages 997 H
  let bs := R4.between 997 100003 H
  have mean : MeanOK (pre++[]) first.mean := by rw [List.append_nil]; exact StrikeGrid.mean997 depth
  have h := fullTrace.sound pre [] bs (Initial.certified_bank depth) links unique positive
    (middle_stages depth) (actual_keys (Nat.le_refl _) H) start_good mean
  obtain ⟨weights,_,cost⟩ := h
  rw [List.nil_append] at weights
  rw [List.append_nil,show first.cost=0 by rfl,show terminal.cost=2703187224197814 by rfl,
    Rat.natCast_ofNat,Rat.zero_add] at cost
  exact ⟨weights,cost⟩

end CoveringSystems.HeightAtoms.MiddleBank

namespace CoveringSystems.StrikeGrid
open DivisorModel

theorem raw100003 {H : Nat} (depth : 60≤H) :
    rawSum [] (R4.finiteStages 100003 H)*(scale : Rat) ≤ 37691645510203351 := by
  have first := raw997 depth
  have next := (HeightAtoms.MiddleBank.certified_middle depth).2
  rw [R4.split_prefix (by decide : 997≤100003),rawSum_append,List.nil_append]
  change _ ≤ (37691645510203351 : Rat)
  grind only

theorem scalar100003_with_credit {H : Nat} (depth : 60≤H) :
    (scalarCost 13225 (R4.finiteStages 100003 H) [1]+
      creditSum (R4.finiteStages 23 H) (R4.between 23 100003 H))*(scale : Rat) ≤ 39531237417485678 := by
  let pre := R4.finiteStages 23 H
  let bs := R4.between 23 100003 H
  have split : R4.finiteStages 100003 H=pre++bs := R4.split_prefix (by decide) H
  have first := Early.nine_prime_bound (H:=H) (by omega)
  have last := raw100003 depth
  rw [split,rawSum_append,List.nil_append] at last
  have z (front small : List PrimeStage) (h : ∀ b∈small,b.prime<29) : rawSum front small=0 := by
    induction small generalizing front with
    | nil => rfl
    | cons b small ih =>
      rw [rawSum,ite_eq_right (Nat.not_le.mpr (h b (by simp))),ih _ (fun x hx => h _ (by simp [hx])),Rat.zero_add]
  have zero : rawSum [] pre=0 := z _ _ (by
    intro b hb
    obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp hb
    rw [(R4.entry_info he).1]; have := List.mem_range.mp hp; omega)
  rw [zero,Rat.zero_add] at last
  have B (b : PrimeStage) (h : b∈bs) : 29≤b.prime ∧ b.δ=(((R4.caps b.prime).val : Nat) : Rat)/10000 := by
    obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp h
    obtain ⟨eq,pr,hcap⟩ := R4.entry_info he
    have ⟨lo,_⟩ := List.mem_range'_1.mp hp
    have bound : 29≤p := by
      by_cases hh : p<29
      · have chk : (List.range' 24 5).all (fun n => !Schedule.primeTest n)=true := by decide +kernel
        have hz := List.all_eq_true.mp chk p (List.mem_range'_1.mpr ⟨lo,by omega⟩)
        simp [(Schedule.primeTest_spec _).mpr pr] at hz
      · omega
    rw [eq]; exact ⟨bound,hcap⟩
  have cap := Rat.mul_le_mul_of_nonneg_right (subtracted_scalar pre bs B) (Rat.natCast_nonneg (a:=scale))
  change scalarCost 13225 pre [1]*(scale : Rat) ≤ _ at first
  rw [split]; change (scalarCost 13225 (pre++bs) [1]+creditSum pre bs)*(scale : Rat) ≤ _
  grind only

end CoveringSystems.StrikeGrid
