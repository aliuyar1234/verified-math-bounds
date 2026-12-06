import CoveringSystems.SavingLedger
import CoveringSystems.RoughDepth

namespace CoveringSystems.SavingLedger
open DivisorModel PrimeStage

private theorem extend_order (p : Nat) (ds : List Nat) {i j : Nat} (le : i≤j) :
    (extend p ds i).Sublist (extend p ds j) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | step h ih => exact ih.trans (List.sublist_append_left ..)

private theorem partial_increments (F : Nat → Rat) (k e : Nat) :
    ((List.range k).map (fun i => flag (decide (i+1≤e))*(F (i+1)-F i))).sum=F (min e k)-F 0 := by
  induction k with
  | zero => simp; grind only
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    by_cases large : k+1≤e
    · have low := Nat.le_trans (Nat.le_succ k) large
      simp only [Nat.min_eq_right low,Nat.min_eq_right large,decide_eq_true large,flag,ite_true,Rat.one_mul]; grind only
    · have low : e≤k := by omega
      simp [Nat.min_eq_left low,Nat.min_eq_left (Nat.le_succ_of_le low),large,flag,Rat.zero_mul,Rat.add_zero]

private theorem mean_sum (m : List (Nat × Rat)) (indices : List Nat) (f : Nat → Nat → Rat) :
    mass m (fun e => (indices.map (fun i => f i e)).sum)=(indices.map (fun i => mass m (f i))).sum := by
  induction indices with
  | nil =>
    have h := mass_mul_right m (fun _ => 1) 0
    simpa only [List.map_nil,List.sum_nil,Rat.mul_zero] using h
  | cons i is ih => simp only [List.map_cons,List.sum_cons,mass_add,ih]

/-- At the chosen prime the finite scalar response pays for the first k
successive marginal costs, each with its geometric tail probability. -/
theorem geometric_response (K : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat)
    {k : Nat} (depth : k≤b.depth+1) (r : Nat → Rat)
    (bounds : ∀ i,i<k → r i ≤ scalarCost K bs (extend b.prime ds (i+1))-scalarCost K bs (extend b.prime ds i)) :
    ((List.range k).map (fun i => b.u^(i+1)*r i)).sum ≤
      b.u*(mass (Exponent.positiveLaw b.u b.depth) (fun v => scalarCost K bs (extend b.prime ds v))-scalarCost K bs ds) := by
  let law := Exponent.positiveLaw b.u b.depth
  let F (i : Nat) := scalarCost K bs (extend b.prime ds i)
  have mono (i j : Nat) (le : i≤j) := scalar_mono K bs (extend_order b.prime ds le)
  have h (e : Nat) : ((List.range k).map (fun i => flag (decide (i+1≤e))*r i)).sum ≤ F e-F 0 := by
    have H := FixedLaw.sum_bound (l:=List.range k) (fun i hi =>
      Rat.mul_le_mul_of_nonneg_left (bounds i (List.mem_range.mp hi))
        (show 0≤flag (decide (i+1≤e)) by unfold flag; split <;> decide))
    apply Rat.le_trans H
    rw [partial_increments F]
    have := mono (min e k) e (Nat.min_le_left ..); dsimp only [F]; grind only
  have P := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one b.depth) h
  rw [mean_sum,Fibre.mass_sub] at P
  have const := mass_mul_right law (fun _ => 1) (F 0)
  simp only [law,Exponent.positiveLaw_total,Rat.one_mul] at const
  rw [const] at P
  have id (i : Nat) (hi : i∈List.range k) :
      mass law (fun e => flag (decide (i+1≤e))*r i)=b.u^i*r i := by
    rw [mass_mul_right,Exponent.positiveLaw_tail _ (by have := List.mem_range.mp hi; omega : i≤b.depth)]
  have sumEq := List.map_congr_left id
  change _ ≤ mass law F-F 0 at P
  rw [sumEq] at P
  have mul := Rat.mul_le_mul_of_nonneg_left P (Rat.le_of_lt b.u_pos)
  rw [← FixedLaw.sum_scale] at mul
  apply Rat.le_trans _ mul
  apply FixedLaw.sum_bound; intro i _; rw [Rat.pow_succ]; grind only

end CoveringSystems.SavingLedger
