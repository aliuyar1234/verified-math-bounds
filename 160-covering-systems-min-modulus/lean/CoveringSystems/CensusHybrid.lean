import CoveringSystems.CensusSuffixSchedule

namespace CoveringSystems.Census.Summary
open DivisorModel Rough

private theorem series_zero_tail (f : Nat → Rat) (zero : ∀ i,0<i → f i=0) (k : Nat) :
    series f k=f 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [series,ih,zero (k+1) (by omega),Rat.add_zero]

private theorem beyond (bs : List PrimeStage) (f : Nat → Rat) (l d : Nat) (le : l≤d) :
    divisorFold l f bs d=0 := by cases bs <;> simp only [divisorFold,ite_eq_left le]

private theorem suffix_sum (bs : List PrimeStage) (f : Nat → Rat) (l : Nat) (supp : ∀ i,l≤i → f i=0)
    (wide : ∀ b∈bs,l≤b.prime) (d : Nat) (hd : 0<d) :
    divisorFold l f bs d=f d := by
  induction bs generalizing d with
  | nil => simp only [divisorFold]; split <;> first | rfl | exact (supp _ (by assumption)).symm
  | cons b bs ih =>
    rw [divisorFold]; split
    · exact (supp _ (by assumption)).symm
    · rw [series_zero_tail _ (by
        intro e he
        have pow : b.prime≤b.prime^e := by simpa using Nat.pow_le_pow_right (by have := b.oneLt; omega : 0<b.prime) (show 1≤e by omega)
        have big : l≤d*b.prime^e := Nat.le_trans (wide b (by simp))
          (Nat.le_trans pow (by simpa using Nat.mul_le_mul_right (b.prime^e) (show 1≤d by omega)))
        rw [beyond bs f _ _ big,Rat.mul_zero])]
      simp only [divisorWeight,ite_true,Nat.pow_zero,Nat.mul_one,Rat.one_mul]
      exact ih (fun q hq => wide q (by simp [hq])) _ hd

private theorem fold_prefix (pre bs : List PrimeStage) (f : Nat → Rat) (l : Nat) (supp : ∀ i,l≤i → f i=0)
    (wide : ∀ b∈bs,l≤b.prime) (d : Nat) (hd : 0<d) :
    divisorFold l f (pre++bs) d=divisorFold l f pre d := by
  induction pre generalizing d with
  | nil =>
    simp only [List.nil_append,suffix_sum bs f l supp wide d hd,divisorFold]
    split <;> first | rfl | exact supp _ (by assumption)
  | cons b pre ih =>
    simp only [List.cons_append,divisorFold]
    split
    · rfl
    · congr 1; funext e
      rw [ih _ (Nat.mul_pos hd (Nat.pow_pos (by have := b.oneLt; omega)))]

theorem hybrid_payment {p a pivot m i amount : Nat} {sample : List PrimeStage} {r : Row}
    (hp : 1<p) (cap : a≤5000) (lo : pivot≤p-1) (cut : cutoff/p≤pivot)
    (eq : R4.finiteStages pivot 0=sample) (index : i<r.size)
    (origin : originCheck p m (r.point i)=true)
    (quoted : (amount:Rat)≤afterLoss sample p a ((r.value i:Rat)/(unit:Rat)))
    {H : Nat} (depth : 60≤H)
    (valid : Valid p a m (sample.map (Early.resetDepth H)++R4.between pivot (p-1) H) r) :
    (amount:Rat)≤StrikeGrid.credit (R4.finiteStages (p-1) H) p a*(StrikeGrid.scale:Rat) := by
  let pre := sample.map (Early.resetDepth H)
  let rest := R4.between pivot (p-1) H
  have he : R4.finiteStages (p-1) H=pre++rest := by rw [R4.split_prefix lo H,finite_reset pivot H,eq]
  have stages (b : PrimeStage) (hb : b∈R4.finiteStages (p-1) H) : 15≤b.depth := by
    obtain ⟨q,_,entry⟩ := List.mem_filterMap.mp hb
    have d : b.depth=H := by unfold Schedule.entry at entry; split at entry <;> cases entry; rfl
    rw [d]; omega
  obtain ⟨num,small⟩ := Bool.and_eq_true_iff.mp origin
  obtain ⟨height,first,second⟩ := of_decide_eq_true num
  have B := valid i index [1] ⟨height,first,second,fun t ht =>
    beq_iff_eq.mp (List.all_eq_true.mp small t (List.mem_range.mpr (by omega)))⟩
  simp only [Rat.natCast_mul,expectation_scale] at B
  have corr : expectation (R4.finiteStages (p-1) H) (fun xs => (loss p a xs:Rat)) [1]≤(r.value i:Rat)/(unit:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (by decide : 0<unit))
    rw [Rat.div_mul_cancel (by decide : (unit:Rat)≠0),he]; exact B
  have L := credit_afterLoss _ hp cap stages _ corr
  unfold afterLoss at L; rw [he] at L
  have support (d : Nat) (hd : cutoff/p+1≤d) : removedColumn p d=0 := by
    have h : cutoff<d*p := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
    have h' : cutoff<d*p^2 := Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left p (show 1≤p by omega); simpa [Nat.pow_two] using this))
    simp [removedColumn,Nat.not_lt.mpr (Nat.le_of_lt h),Nat.not_lt.mpr (Nat.le_of_lt h')]
  have wide (b : PrimeStage) (hb : b∈rest) : cutoff/p+1≤b.prime := by
    obtain ⟨q,hq,en⟩ := List.mem_filterMap.mp hb
    have l := (List.mem_range'_1.mp hq).1
    rw [(R4.entry_info en).1]; omega
  rw [fold_prefix pre rest _ _ support wide _ (by decide),show pre=sample.map (Early.resetDepth H) from rfl,Early.fold_reset] at L
  rw [he]; exact Rat.le_trans quoted L

end CoveringSystems.Census.Summary
