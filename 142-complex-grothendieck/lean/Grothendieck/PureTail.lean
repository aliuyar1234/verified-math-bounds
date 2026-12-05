import Grothendieck.PureMass

open Polynomial Finset Filter
open scoped Polynomial Real Topology

namespace Grothendieck.Pure

noncomputable def composed (P : ℝ[X]) (n : ℕ) : ℝ :=
  ∑ d∈range (n+1), (π*(scalarCoefficient d:ℝ))*(P^d).coeff n

private theorem scale_nonneg (d : ℕ) : 0≤π*(scalarCoefficient d:ℝ) :=
  mul_nonneg Real.pi_pos.le (by exact_mod_cast scalarCoefficient_nonneg d)

private theorem power_dominates (P Q : ℝ[X]) (h : ∀ i, |P.coeff i|≤Q.coeff i) (d n : ℕ) :
    |(P^d).coeff n|≤(Q^d).coeff n := by
  induction d generalizing n with
  | zero =>
    simp [Polynomial.coeff_one,apply_ite abs]
  | succ d ih =>
    rw [pow_succ,pow_succ,Polynomial.coeff_mul,Polynomial.coeff_mul]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul]
    exact mul_le_mul (ih _) (h _) (abs_nonneg _) ((abs_nonneg _).trans (ih _))

theorem composed_dominates (P Q : ℝ[X]) (h : ∀ i, |P.coeff i|≤Q.coeff i) (n : ℕ) :
    |composed P n|≤composed Q n := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro d _
  rw [abs_mul,abs_of_nonneg (scale_nonneg d)]
  exact mul_le_mul_of_nonneg_left (power_dominates P Q h d n) (scale_nonneg d)

private theorem coeffs_prefix {Q : ℝ[X]} (h : ∀ i, 0≤Q.coeff i) (N : ℕ) :
    ∑ i∈range N, Q.coeff i≤Q.eval 1 := by
  let L := max N (Q.natDegree+1)
  have he := Q.eval_eq_sum_range' (show Q.natDegree<L from lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)) (1:ℝ)
  simp only [one_pow,mul_one] at he
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left ..)) (fun i _ _ => h i)

theorem composed_mass (P : ℝ[X]) (hp : ∀ i, 0≤P.coeff i) (h1 : P.eval 1≤1) :
    Summable (composed P) ∧ ∑' n, composed P n ≤ 1 := by
  have hd (i : ℕ) : |P.coeff i|≤P.coeff i := (abs_of_nonneg (hp i)).le
  have hn (n) : 0≤composed P n := (abs_nonneg _).trans (composed_dominates P P hd n)
  have hpow (d n) : 0≤(P^d).coeff n := (abs_nonneg _).trans (power_dominates P P hd d n)
  have he0 : 0≤P.eval 1 := (show (0:ℝ)=∑ j∈range 0, P.coeff j by simp) ▸ coeffs_prefix hp 0
  have bound (N : ℕ) : ∑ n∈range N, composed P n ≤ 1 := by
    calc
      _ ≤ ∑ n∈range N, ∑ d∈range N, (π*(scalarCoefficient d:ℝ))*(P^d).coeff n := by
        apply sum_le_sum
        intro n h
        apply sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp h))
        exact fun d _ _ => mul_nonneg (scale_nonneg _) (hpow _ _)
      _ = ∑ d∈range N, (π*(scalarCoefficient d:ℝ))*(∑ n∈range N, (P^d).coeff n) := by
        rw [sum_comm]
        simp only [mul_sum]
      _ ≤ ∑ d∈range N, π*(scalarCoefficient d:ℝ) := by
        apply sum_le_sum
        intro d _
        apply mul_le_of_le_one_right (scale_nonneg _)
        exact (coeffs_prefix (hpow d) N).trans (by rw [eval_pow]; exact pow_le_one₀ he0 h1)
      _ ≤ 1 := finite_mass _
  have hs := summable_of_sum_range_le hn bound
  exact ⟨hs,le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall bound)⟩

/-- Only the positive polynomial's finite odd-degree prefix is needed to bound
the whole remaining signed helper series. -/
theorem composed_odd_tail (P Q : ℝ[X]) (h : ∀ i, |P.coeff i|≤Q.coeff i) (hq : Q.eval 1≤1) (N : ℕ) :
    (∑' k : ℕ, |composed P (2*(k+N)+1)|) ≤ 1-∑ k∈range N, composed Q (2*k+1) := by
  obtain ⟨hs,hm⟩ := composed_mass Q (fun i => (abs_nonneg _).trans (h i)) hq
  have he (k) : 0≤composed Q k := (abs_nonneg _).trans (composed_dominates P Q h k)
  have hj : Function.Injective (fun k : ℕ => 2*k+1) := by intro a b h; change 2*a+1=2*b+1 at h; omega
  have ht := hs.comp_injective hj
  have hu := tsum_comp_le_tsum_of_inj hs he hj
  let g (k : ℕ) := composed Q (2*k+1)
  have hg : Summable g := ht
  have htail := (summable_nat_add_iff (f:=g) N).2 hg
  have ha (k : ℕ) : |composed P (2*(k+N)+1)|≤g (k+N) := composed_dominates P Q h _
  have habs := htail.of_nonneg_of_le (fun _ => abs_nonneg _) ha
  have hle := habs.tsum_le_tsum ha htail
  have htotal := hg.sum_add_tsum_nat_add N
  change (∑' k, g k)≤_ at hu
  change _≤1-∑ k∈range N, g k
  linarith

end Grothendieck.Pure
