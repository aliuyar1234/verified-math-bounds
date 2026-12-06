import CoveringSystems.MinimumDebit

namespace CoveringSystems.HeightAtoms
open DivisorModel PrimeStage

structure PrefixBank where
  size : Nat
  height : Nat → Nat
  weight : Nat → Nat
  below : Nat → Nat
  above : Nat → Nat

def baseCheck (b : PrefixBank) :=
  b.below 0==0 && b.above b.size==0 &&
  (List.range b.size).all (fun i =>
    (b.below (i+1)==b.below i+b.weight i) &&
    (b.above i==b.above (i+1)+b.weight i/b.height i) &&
    (i+1==b.size || decide (b.height i<b.height (i+1))))

structure BaseValid (b : PrefixBank) (pre : List PrimeStage) : Prop where
  masses : Valid pre b.height b.weight b.size
  checked : baseCheck b=true

private theorem prefixInfo (b : PrefixBank) (ok : baseCheck b=true) :
    b.below 0=0 ∧ b.above b.size=0 ∧
    ∀ i, i<b.size → b.below (i+1)=b.below i+b.weight i ∧
      b.above i=b.above (i+1)+b.weight i/b.height i ∧ (i+1=b.size ∨ b.height i<b.height (i+1)) := by
  obtain ⟨hl,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp hl
  refine ⟨beq_iff_eq.mp first,beq_iff_eq.mp last,?_⟩
  intro i hi
  have H := List.all_eq_true.mp all i (List.mem_range.mpr hi)
  simpa only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] using H

private theorem strictly_sorted (b : PrefixBank) (ok : baseCheck b=true) {i j : Nat} (h : i<j) (hj : j<b.size) :
    b.height i<b.height j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := ((prefixInfo b ok).2.2 j (by omega)).2.2.resolve_left (by omega)
    by_cases eq : i=j
    · simpa [eq] using step
    · exact Nat.lt_trans (ih (by omega) (by omega)) step

private theorem prefix_exact (b : PrefixBank) (ok : baseCheck b=true) (k : Nat) (hk : k≤b.size) :
    b.below k=weightedSum b.weight (List.range k) := by
  induction k with
  | zero => exact (prefixInfo b ok).1
  | succ k ih =>
    rw [((prefixInfo b ok).2.2 k (by omega)).1,ih (by omega)]
    simp [weightedSum,List.range_succ,List.sum_append]

private theorem suffix_exact (b : PrefixBank) (ok : baseCheck b=true) (k len : Nat) (endHere : k+len=b.size) :
    b.above k=ordinarySum b.height b.weight (List.range' k len) := by
  induction len generalizing k with
  | zero => simp only [Nat.add_zero] at endHere; subst k; exact (prefixInfo b ok).2.1
  | succ len ih =>
    rw [((prefixInfo b ok).2.2 k (by omega)).2.1,ih (k+1) (by omega)]
    simp [ordinarySum,List.range'_succ,Nat.add_comm]

def minimumAt (b : PrefixBank) (num den k : Nat) := b.below k + b.above k*num/den

def cutOK (b : PrefixBank) (num den k : Nat) :=
  decide (k≤b.size ∧ (k=0 ∨ b.height (k-1)*den≤num) ∧ (k=b.size ∨ num<b.height k*den))

theorem minimumAt_sound (b : PrefixBank) (pre : List PrimeStage) (valid : BaseValid b pre)
    (num den k : Nat) (hden : 0<den) (cut : cutOK b num den k=true) :
    (minimumAt b num den k : Rat) ≤ (FixedLaw.scale : Rat)*
      value pre (fun n => min (n : Rat) ((num : Rat)/(den : Rat))) := by
  obtain ⟨hk,lo,hi⟩ := of_decide_eq_true cut
  let xs := List.range k
  let ys := List.range' k (b.size-k)
  have joined : xs++ys=List.range b.size := by
    dsimp [xs,ys]
    rw [List.range_eq_range',List.range_eq_range']
    have he := List.range'_append_1 (s:=0) (m:=k) (n:=b.size-k)
    simpa [Nat.add_sub_of_le hk] using he
  have distinct : ((xs++ys).map b.height).Nodup := by
    rw [joined]
    apply List.Pairwise.imp (fun h => Nat.ne_of_lt h)
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j _ hj he
    simp only [List.getElem_range]; exact strictly_sorted b valid.checked he (by simpa using hj)
  have hd := Rat.natCast_pos.mpr hden
  have div := Rat.div_mul_cancel (a:=(num : Rat)) (Rat.ne_of_gt hd)
  have H := prefix_suffix (x := (num : Rat)/(den : Rat)) pre xs ys b.height b.weight distinct
    (by intro i h; rw [joined] at h; exact valid.masses i (List.mem_range.mp h))
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=num)) (Rat.le_of_lt (Rat.inv_pos.mpr hd)))
    (by intro i h
        have h1 := List.mem_range.mp h
        have order : b.height i ≤ b.height (k-1) := by
          by_cases eq : i=k-1
          · rw [eq]; exact Nat.le_refl _
          · exact Nat.le_of_lt (strictly_sorted b valid.checked (by omega) (by omega))
        have v := Nat.le_trans (Nat.mul_le_mul_right den order) (lo.resolve_left (by omega))
        apply Rat.le_of_mul_le_mul_right _ hd
        rw [div]; simpa only [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr v)
    (by intro i h
        have ⟨h0,h1⟩ := List.mem_range'_1.mp h
        have order : b.height k ≤ b.height i := by
          by_cases eq : i=k
          · rw [eq]; exact Nat.le_refl _
          · exact Nat.le_of_lt (strictly_sorted b valid.checked (by omega) (by omega))
        have v := Nat.lt_of_lt_of_le (hi.resolve_left (by omega)) (Nat.mul_le_mul_right den order)
        apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hd)
        rw [div]; simpa only [Rat.natCast_mul] using Rat.natCast_lt_natCast.mpr v)
  rw [← prefix_exact b valid.checked k hk,← suffix_exact b valid.checked k (b.size-k) (by omega)] at H
  have f : ((b.above k*num/den : Nat) : Rat) ≤ (b.above k : Rat)*((num : Rat)/(den : Rat)) := by
    apply FixedLaw.floor_bound hden
    rw [Rat.mul_assoc,div,Rat.natCast_mul]; exact Rat.le_refl
  unfold minimumAt; rw [Rat.natCast_add]; grind only

end CoveringSystems.HeightAtoms
