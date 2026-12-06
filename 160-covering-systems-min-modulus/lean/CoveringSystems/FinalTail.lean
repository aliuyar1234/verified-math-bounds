import CoveringSystems.TailCombine

namespace CoveringSystems.DivisorModel
open PrimeStage PrimeIndex

private theorem tail_indices_of_primes {front tail : List PrimeStage}
    (sorted : (front++tail).Pairwise (fun b c => b.prime < c.prime))
    (primes : ∀ b ∈ front++tail, IsPrime b.prime) (large : ∀ b ∈ tail, 300000000 ≤ b.prime) :
    TailIndices front.length tail := by
  induction tail generalizing front with
  | nil => trivial
  | cons b bs ih =>
    let pre := front++[b]
    have he : front++b::bs = pre++bs := by simp [pre]
    have ⟨hl,_,hcross⟩ := List.pairwise_append.mp sorted
    have hb := large b (by simp)
    have hsort : pre.Pairwise (fun x y => x.prime < y.prime) := (List.pairwise_append.mp (he ▸ sorted)).1
    have hnd : (pre.map prime).Nodup := List.pairwise_map.mpr (hsort.imp (fun h => Nat.ne_of_lt h))
    have hn := fourteen_mul_prime_count_lt hb hnd (by
      intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have hp := primes q (he ▸ (List.mem_append_left _ hq))
      refine ⟨hp,?_⟩
      rcases List.mem_append.mp hq with h | h
      · exact Nat.le_of_lt (hcross q h b (by simp))
      · have heq : q = b := by simpa using h
        rw [heq]; exact Nat.le_refl _)
    refine ⟨by omega,by simpa [pre] using hn,?_⟩
    simpa [pre] using ih (front := pre) (he ▸ sorted) (he ▸ primes) (fun q hq => large q (by simp [hq]))

private theorem expectation_on_positive (bs : List PrimeStage) {ds : List Nat} (hd : ∀ d ∈ ds, 0 < d)
    {f g : List Nat → Rat} (h : ∀ xs, (∀ x ∈ xs, 0 < x) → f xs ≤ g xs) :
    expectation bs f ds ≤ expectation bs g ds := by
  induction bs generalizing ds with
  | nil => exact h ds hd
  | cons b bs ih =>
    apply Bellman.kernel_mono (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos)) b.cap_bound (ih hd)
    exact mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one _)
      (fun v => ih (positive_extend (by have := b.oneLt; omega : 0 < b.prime) hd v))

private theorem expectation_mul (bs : List PrimeStage) (f : List Nat → Rat) (k : Rat) (ds : List Nat) :
    expectation bs (fun xs => f xs*k) ds = expectation bs f ds*k := by
  induction bs generalizing ds with
  | nil => rfl
  | cons b bs ih => simp only [expectation,ih,mass_mul_right,Bellman.kernel]; grind only

theorem product_nonneg (bs : List PrimeStage) : 0 ≤ (bs.map momentFactor).prod := by
  induction bs with
  | nil => decide
  | cons b bs ih => exact Rat.mul_nonneg (factor_nonneg b) ih

/-- The uniform remainder after the finite prime cutoff. `R` is expressed in ordinary
charge units. Its sole numerical condition is the entering third moment divided by the
square of the number of primes in the prefix, with the displayed R4 constant. -/
theorem finite_prefix_bound (K : Nat) (front tail : List PrimeStage)
    (sorted : (front++tail).Pairwise (fun b c => b.prime < c.prime))
    (primes : ∀ b ∈ front++tail, IsPrime b.prime) (large : ∀ b ∈ tail, 300000000 ≤ b.prime)
    (half : ∀ b ∈ tail, b.δ=1/2) {R : Rat} (hR : 0 ≤ R)
    (reserve : (front.map momentFactor).prod ≤ (Tail.chargeScale*R)*(front.length : Rat)^2) :
    jointCost K (front++tail) [1] ≤ jointCost K front [1]+R := by
  have h1 := cut_horizon K front tail [1]
  have h2 := expectation_on_positive front (ds := [1]) (by simp) (reserve_bounds_scalar K tail half)
  rw [expectation_mul, moment_product] at h2
  have scale : 0 < Tail.chargeScale := by decide +kernel
  have hr := reserve_bound (tail_indices_of_primes sorted primes large)
    (Rat.mul_nonneg (Rat.le_of_lt scale) hR) (product_nonneg front) reserve
  have h3 : (front.map momentFactor).prod*cubicReserve tail ≤ R := by
    apply Rat.le_of_mul_le_mul_left (c := Tail.chargeScale) _ scale
    simpa only [Rat.mul_assoc] using hr
  simp at h2; grind only

end CoveringSystems.DivisorModel
