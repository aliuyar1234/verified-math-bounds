import CoveringSystems.LateGrid.Price27
import CoveringSystems.ScalarAfter31
import CoveringSystems.FiniteBound

namespace CoveringSystems.StrikeGrid
open DivisorModel

theorem late300M {H : Nat} (depth : 60≤H) :
    rawSum (R4.finiteStages 100003 H) (R4.between 100003 300000000 H)*(scale:Rat) ≤ 58187399569275 :=
  BandSieve.LateGrid.through223 depth

theorem creditSum_append (pre bs cs : List PrimeStage) :
    creditSum pre (bs++cs)=creditSum pre bs+creditSum (pre++bs) cs := by
  induction bs generalizing pre with
  | nil => simp [creditSum,Rat.zero_add]
  | cons b bs ih =>
    simp only [List.cons_append,creditSum,ih,List.append_assoc,List.nil_append,Rat.add_assoc]

theorem credit_nonneg (pre : List PrimeStage) (p a : Nat) : 0≤credit pre p a := by
  have E := expectation_ordered pre (ds:=[1]) (by simp) (f:=fun _ => 0)
    (g:=fun ds => (Rough.clipped p a ds:Rat)) (fun _ _ => Rat.natCast_nonneg)
  rw [expectation_constant] at E
  let d := (10000-a)*Rough.den p
  have D : 0≤(d:Rat)⁻¹ := by
    by_cases h : d=0
    · simp [h,Rat.inv_zero]
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))
  exact Rat.mul_nonneg E D

theorem creditSum_nonneg (pre bs : List PrimeStage) : 0≤creditSum pre bs := by
  induction bs generalizing pre with
  | nil => exact Rat.le_refl
  | cons b bs ih =>
    unfold creditSum; apply Rat.add_nonneg _ (ih _)
    split
    · exact credit_nonneg ..
    · exact Rat.le_refl

theorem between_append {l m n : Nat} (left : l≤m) (right : m≤n) (H : Nat) :
    R4.between l n H=R4.between l m H++R4.between m n H := by
  have eq := R4.split_prefix (Nat.le_trans left right) H
  rw [R4.split_prefix right H,R4.split_prefix left H,List.append_assoc] at eq
  exact (List.append_cancel_left eq).symm

private theorem schedule_info {l h H : Nat} {b : PrimeStage} (mem : b∈R4.between l h H) :
    l<b.prime ∧ b.δ=(((R4.caps b.prime).val:Nat):Rat)/10000 := by
  obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp mem
  obtain ⟨q,_,cap⟩ := R4.entry_info he
  have low := (List.mem_range'_1.mp hp).1
  rw [q]; exact ⟨by omega,cap⟩

attribute [local irreducible] R4.finiteStages R4.between rawSum creditSum scalarCost jointCost

private theorem combine_balance (s u c ex rem raw : Rat)
    (late : raw*(scale:Rat)≤58187399569275)
    (base : (s+(c+ex))*(scale:Rat)≤33503381830966947)
    (step : u+rem≤s+raw) (non : 0≤rem) (positive : 0≤ex) : (u+c)*(scale:Rat)≤33561569230536222 := by
  change raw*18014398509481984≤_ at late
  change _*18014398509481984≤_ at base ⊢
  grind only

theorem scalar300M_after31 {H : Nat} (depth : 60≤H) :
    (scalarCost 13225 (R4.finiteStages 300000000 H) [1]+
      creditSum (R4.finiteStages 31 H) (R4.between 31 13224 H))*(scale:Rat)≤33561569230536222 := by
  let front := R4.finiteStages 100003 H
  let tail := R4.between 100003 300000000 H
  have late := late300M depth
  have bound := subtracted_scalar front tail (by
    intro b hb
    have info := schedule_info (l:=100003) (h:=300000000) (H:=H) hb
    exact ⟨by omega,info.2⟩)
  have no := creditSum_nonneg front tail
  have old := scalar100003_after31 depth
  rw [between_append (l:=31) (m:=13224) (n:=100003) (by decide) (by decide) H,creditSum_append] at old
  have unused := creditSum_nonneg (R4.finiteStages 31 H++R4.between 31 13224 H) (R4.between 13224 100003 H)
  rw [R4.split_prefix (by decide : 100003≤300000000) H]
  change (scalarCost 13225 (front++tail) [1]+_)*_≤_
  change rawSum front tail*(scale:Rat)≤_ at late
  change (scalarCost 13225 front [1]+_)*_≤_ at old
  exact combine_balance _ _ _ _ _ _ late old bound no unused

end CoveringSystems.StrikeGrid

namespace CoveringSystems.R4
open DivisorModel StrikeGrid

private theorem close_balance (s c j : Rat)
    (upper : (s+c)*(scale:Rat)≤33561569230536222)
    (lower : 15547692984417134 < (c+(s-j))*(scale:Rat)) : j*(scale:Rat)<18013876246119088 := by
  change _*18014398509481984≤_ at upper
  change _< _*18014398509481984 at lower
  change _*18014398509481984<_ ; grind only

theorem minimum_modulus_of_credits
    (credits : ∀ H, 300000000≤H →
      15547692984417134 <
        (creditSum (finiteStages 31 H) (between 31 13224 H)+saving 13225 (finiteStages 300000000 H) [1])*(scale:Rat))
    (S : List (Nat × Int))
    (hmod : ∀ p ∈ S, 1 < p.1)
    (hdist : (S.map Prod.fst).Nodup)
    (hcov : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ (n - p.2)) :
    ∃ p ∈ S, p.1 ≤ 13224 := by
  apply minimum_modulus_of_finite_bound _ S hmod hdist hcov
  intro H h
  have scalar := scalar300M_after31 (H:=H) (by omega)
  have balance := credits H h
  unfold saving at balance
  change jointCost 13225 (finiteStages 300000000 H) [1]*(scale:Rat)<_
  exact close_balance _ _ _ scalar balance

end CoveringSystems.R4
