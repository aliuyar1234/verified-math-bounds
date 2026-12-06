import CoveringSystems.SavingTailReceipts

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage Census.Summary HeightAtoms

def tailSchedule (lo hi low high n : Nat) :=
  let ks:=Middle.keys lo hi
  decide (ks.length=n) && ks.all (fun z => decide (13225≤z.1 ∧ z.1≤hi ∧ low≤z.2 ∧ z.2≤high))

theorem scheduled_tail {r k pivot lo hi low high H earlier v n : Nat} (base : List Nat) (pos : ∀ d∈base,0<d)
    (rp : 0<r) (start : 28≤pivot) (later : pivot≤lo) (order : lo≤hi) (small : low≤5000)
    (stop : hi≤100003) (depth : 60≤H) (check : tailSchedule lo hi low high n=true)
    (g : Geometry) (wt : Nat → Nat) (law : Good g wt (R4.between 28 pivot H)) (positive : ∀ i,i<g.size → 0<g.height i)
    (unique : ((List.range g.size).map g.height).Nodup) (quote : v≤subtotal g wt (tailPrice hi low high base.length r k))
    (before : Budget r k 3 lo H earlier base) : Budget r k 3 hi H (earlier+n*v) base := by
  obtain ⟨len,all⟩:=Bool.and_eq_true_iff.mp check
  have actual:=Middle.actual_keys (lo:=lo) stop H
  rw [←actual,List.length_map] at len
  have count:=of_decide_eq_true len
  rw [←count]
  apply tail_budget base pos rp start later order small _ g wt law positive unique quote before
  intro b mem
  have item : StrikeGrid.schedulePair b∈(R4.between lo hi H).map StrikeGrid.schedulePair := List.mem_map.mpr ⟨b,mem,rfl⟩; rw [actual] at item
  obtain ⟨p,h,he⟩:=List.mem_filterMap.mp mem
  obtain ⟨key,_,rate⟩:=R4.entry_info he
  have bd : b.depth=H := by unfold Schedule.entry at he; split at he <;> cases he; rfl
  obtain ⟨big,up,l,u⟩:=of_decide_eq_true (List.all_eq_true.mp all (StrikeGrid.schedulePair b) item)
  change low≤(R4.caps b.prime).val at l
  change (R4.caps b.prime).val≤high at u
  rw [key] at l u
  have weigh {x y : Nat} (le : x≤y) : (x:Rat)/10000≤(y:Rat)/10000 := by
    simp only [Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) (by decide +kernel)
  exact ⟨big,up,rate ▸ weigh l,rate ▸ weigh u,by omega⟩

end CoveringSystems.SavingLedger.RoughStage
