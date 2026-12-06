import CoveringSystems.BandProduct

namespace CoveringSystems.BandSieve

def reciprocalSum (ps : List Rat) := (ps.map (fun p => p⁻¹)).sum

private theorem tangent (p m : Rat) (hp : 0<p) : 2*m-p ≤ m^2*p⁻¹ := by
  have sq : 0≤(p-m)*(p-m) := by
    by_cases h : 0≤p-m
    · exact Rat.mul_nonneg h h
    · have h' : 0≤m-p := by grind only
      have hh := Rat.mul_nonneg h' h'; grind only
  apply Rat.le_of_mul_le_mul_right _ hp
  have inv := Rat.inv_mul_cancel p (Rat.ne_of_gt hp)
  rw [Rat.mul_assoc,inv,Rat.mul_one]; grind only

private theorem tangent_sum (ps : List Rat) (m : Rat) (positive : ∀ p∈ps, 0<p) :
    2*m*(ps.length : Rat)-ps.sum ≤ m^2*reciprocalSum ps := by
  induction ps with
  | nil => simp [reciprocalSum,Rat.mul_zero]; decide +kernel
  | cons p ps ih =>
    have H := ih (fun q hq => positive q (by simp [hq]))
    have T := tangent p m (positive p (by simp))
    simp only [reciprocalSum,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat] at H ⊢
    grind only

private theorem positive_sum {ps : List Rat} (nonempty : ps≠[]) (pos : ∀ p∈ps,0<p) : 0<ps.sum := by
  cases ps with
  | nil => contradiction
  | cons p ps =>
    have tail (xs : List Rat) (h : ∀ x∈xs,0<x) : 0≤xs.sum := by
      induction xs with
      | nil => decide
      | cons a xs ih => exact Rat.add_nonneg (Rat.le_of_lt (h a (by simp))) (ih (fun q hq => h q (by simp [hq])))
    have P := pos p (by simp)
    have S := tail ps (fun q hq => pos q (by simp [hq])); simp only [List.sum_cons]; grind only

theorem harmonic_lower (ps : List Rat) (hn : ps≠[]) (pos : ∀ p∈ps,0<p) :
    (ps.length : Rat)^2/ps.sum ≤ reciprocalSum ps := by
  let N := (ps.length : Rat)
  let T := ps.sum
  have len : 0<N := Rat.natCast_pos.mpr (List.length_pos_iff.mpr hn)
  have total : 0<T := positive_sum hn pos
  let m := T/N
  have cancel : m*N=T := Rat.div_mul_cancel (Rat.ne_of_gt len)
  have H := tangent_sum ps m pos
  change 2*m*N-T ≤ m^2*reciprocalSum ps at H
  have H' := Rat.mul_le_mul_of_nonneg_right H (Rat.pow_nonneg (n:=2) (Rat.le_of_lt len))
  have lhs : (2*m*N-T)*N^2=T*N^2 := by rw [← cancel]; grind only
  have rhs : (m^2*reciprocalSum ps)*N^2=T*(reciprocalSum ps*T) := by rw [← cancel]; grind only
  rw [lhs,rhs] at H'
  have final := Rat.le_of_mul_le_mul_left H' total
  apply Rat.le_of_mul_le_mul_right _ total
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt total)]

private theorem zero_sum (ps : List Rat) (c : Rat) :
    (ps.map (fun p => 1-c*p⁻¹)).sum=(ps.length : Rat)-c*reciprocalSum ps := by
  induction ps with
  | nil => simp [reciprocalSum,Rat.mul_zero]; decide +kernel
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,reciprocalSum,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat] at ih ⊢
    grind only

/-- All-zero weight in a band, using only its number and sum of primes. -/
theorem zero_product (ps : List Rat) {c : Rat} (hc : 0≤c) (hn : ps≠[])
    (pos : ∀ p∈ps,0<p) (valid : ∀ p∈ps,c*p⁻¹≤1)
    (below : 0<1-c*(ps.length : Rat)/ps.sum) :
    (ps.map (fun p => 1-c*p⁻¹)).prod ≤ (1-c*(ps.length : Rat)/ps.sum)^ps.length := by
  have H := harmonic_lower ps hn pos
  have HW := Rat.mul_le_mul_of_nonneg_left H hc
  have div : c*((ps.length : Rat)^2/ps.sum)=(ps.length : Rat)*(c*(ps.length : Rat)/ps.sum) := by
    simp only [Rat.div_def]; grind only
  rw [div] at HW
  have L := product_by_mean (ps.map (fun p => 1-c*p⁻¹)) below
    (by intro x hx; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx; have := valid p hp; grind only)
    (by rw [zero_sum,List.length_map]; grind only)
  simpa only [List.length_map] using L

/-- Secant for the reciprocal on one interval. Its sum bounds the odds of
one divisor doubling in terms of just the sum of prime values. -/
theorem reciprocal_secant {l p h c : Rat} (left : c<l) (lo : l≤p) (hi : p≤h) :
    (p-c)⁻¹*((l-c)*(h-c)) ≤ l+h-p-c := by
  have pos : 0<p-c := by grind only
  have inv := Rat.inv_mul_cancel (p-c) (Rat.ne_of_gt pos)
  have gap := Rat.mul_nonneg (show 0≤p-l by grind only) (show 0≤h-p by grind only)
  apply Rat.le_of_mul_le_mul_right _ pos
  calc
    _ = (l-c)*(h-c)*((p-c)⁻¹*(p-c)) := by grind only
    _ ≤ _ := by rw [inv,Rat.mul_one]; grind only

theorem reciprocal_secant_sum (ps : List Rat) {l h c : Rat} (left : c<l)
    (bounds : ∀ p∈ps,l≤p ∧ p≤h) :
    (ps.map (fun p => (p-c)⁻¹)).sum*((l-c)*(h-c)) ≤ (ps.length : Rat)*(l+h-c)-ps.sum := by
  induction ps with
  | nil => simp [Rat.zero_mul]; decide +kernel
  | cons p ps ih =>
    have H := ih (fun q hq => bounds q (by simp [hq]))
    have ⟨lo,hi⟩ := bounds p (by simp)
    have T := reciprocal_secant left lo hi
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]; grind only

end CoveringSystems.BandSieve
