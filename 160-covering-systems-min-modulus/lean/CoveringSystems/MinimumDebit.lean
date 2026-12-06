import CoveringSystems.ScalarProjection

namespace CoveringSystems.HeightAtoms
open DivisorModel PrimeStage

def weightedSum (w : Nat → Nat) (is : List Nat) := (is.map w).sum
def ordinarySum (h w : Nat → Nat) (is : List Nat) := (is.map (fun i => w i/h i)).sum

private theorem sumCast (is : List Nat) (w : Nat → Nat) :
    (((is.map w).sum : Nat) : Rat)=(is.map (fun i => (w i : Rat))).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]

private theorem sumRatAppend (xs ys : List Rat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih,Rat.add_assoc]

/-- Prefix size-biased masses and suffix ordinary masses bound the expected
minimum for any cut separating the retained heights at the given threshold. -/
theorem prefix_suffix (pre : List PrimeStage) (low high : List Nat) (h w : Nat → Nat)
    (distinct : ((low++high).map h).Nodup)
    (valid : ∀ i ∈ low++high, (w i : Rat)≤(FixedLaw.scale : Rat)*(h i : Rat)*probability pre (h i))
    {x : Rat} (nonneg : 0≤x)
    (lower : ∀ i ∈ low, (h i : Rat)≤x) (upper : ∀ i ∈ high, x<(h i : Rat)) :
    (weightedSum w low : Rat)+(ordinarySum h w high : Rat)*x ≤
      (FixedLaw.scale : Rat)*value pre (fun n => min (n : Rat) x) := by
  let f (n : Nat) := min (n : Rat) x
  have H := subset_sum pre ((low++high).map h) distinct f (by intro n; have := Rat.natCast_nonneg (a:=n); dsimp [f]; grind)
  have HI := Rat.mul_le_mul_of_nonneg_left H (Rat.natCast_nonneg (a:=FixedLaw.scale))
  refine Rat.le_trans ?_ HI
  simp only [List.map_append,sumRatAppend,Rat.mul_add,List.map_map,Function.comp_def]
  rw [← FixedLaw.sum_scale,← FixedLaw.sum_scale]
  have L : (weightedSum w low : Rat) ≤ (low.map (fun i => (FixedLaw.scale : Rat)*(probability pre (h i)*f (h i)))).sum := by
    unfold weightedSum; rw [sumCast]; apply FixedLaw.sum_bound
    intro i hi
    have le := valid i (List.mem_append_left _ hi)
    have hm : f (h i)=(h i : Rat) := by dsimp [f]; have := lower i hi; grind
    rw [hm]; grind only
  have R : (ordinarySum h w high : Rat)*x ≤ (high.map (fun i => (FixedLaw.scale : Rat)*(probability pre (h i)*f (h i)))).sum := by
    unfold ordinarySum; rw [sumCast]
    have dis (xs : List Nat) :
        (xs.map (fun i => ((w i/h i : Nat) : Rat))).sum*x=
        (xs.map (fun i => ((w i/h i : Nat) : Rat)*x)).sum := by
      induction xs with
      | nil => simp [Rat.zero_mul]
      | cons i xs ih => simp only [List.map_cons,List.sum_cons,Rat.add_mul,ih]
    rw [dis]; apply FixedLaw.sum_bound
    intro i hi
    have ht := upper i hi
    have pos := Rat.natCast_pos.mp (show 0<(h i : Rat) by grind only)
    have le := valid i (List.mem_append_right _ hi)
    have floor : ((w i/h i : Nat) : Rat) ≤ (FixedLaw.scale : Rat)*probability pre (h i) := by
      apply FixedLaw.floor_bound pos; grind only
    have hm : f (h i)=x := by dsimp [f]; grind
    rw [hm]; have hmul := Rat.mul_le_mul_of_nonneg_right floor nonneg; grind only
  grind only

/-- Subtracting a certified minimum from the unrestricted mean bounds the
scaled hinge under the full divisor law. -/
theorem hinge_from_minimum (pre : List PrimeStage) {t : Rat} {M L : Nat}
    (mean : value pre (fun n => (n : Rat))*(FixedLaw.scale : Rat) ≤ (M : Rat))
    (small : (L : Rat) ≤ (FixedLaw.scale : Rat)*value pre (fun n => min (n : Rat) t)) :
    heightHinge pre 1 t*(FixedLaw.scale : Rat) ≤ (M : Rat)-(L : Rat) := by
  have id (n : Nat) : max 0 (1*(n : Rat)-t)=(n : Rat)-min (n : Rat) t := by grind
  unfold heightHinge
  simp only [id,expectation_sub]
  unfold value at mean small
  grind only

end CoveringSystems.HeightAtoms
