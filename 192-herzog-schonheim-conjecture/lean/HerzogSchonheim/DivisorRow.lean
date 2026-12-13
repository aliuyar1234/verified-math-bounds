module

public import HerzogSchonheim.Density
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A finite geometric bound for the divisors seen by one coset

Each prime coordinate is summed in both directions from the exponent
of the projected index. Rational upper bounds on reciprocal square roots
suffice, so there is no series or limiting argument.
-/

@[expose] public section
namespace HerzogSchonheim.DivisorRow
open Finset

def gap (a b : ℕ) := (a-b) + (b-a)

private theorem geo {x : ℚ} (hx : 0 ≤ x) (hu : x < 1) (m : ℕ) :
    (∑ i ∈ range m, x^i) ≤ 1/(1-x) := by
  induction m with
  | zero => simp; exact hu.le
  | succ m ih =>
    rw [sum_range_succ',pow_zero]
    simp_rw [pow_succ']
    rw [← mul_sum]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left ih hx) le_rfl)
    have h := sub_pos.mpr hu
    field_simp
    linarith

theorem row {x : ℚ} (hx : 0 ≤ x) (hu : x < 1) {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ range (b+1), x ^ gap a i ≤ (1+x)/(1-x) := by
  rw [show b+1 = a + ((b-a)+1) by omega, sum_range_add]
  have e : ∑ i ∈ range a, x ^ gap a i = x * ∑ i ∈ range a, x^i := by
    rw [← sum_range_reflect, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show gap a (a-1-i) = i+1 by unfold gap; omega,pow_succ']
  have f (i : ℕ) : gap a (a+i) = i := by unfold gap; omega
  simp_rw [e,f]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (geo hx hu a) hx)
    (geo hx hu (b-a+1)))
  have ht := sub_pos.mpr hu
  field_simp
  linarith

private theorem scale {q x : ℚ} (hq : 0 ≤ q) (hx : 1 ≤ q*x^2) (a b : ℕ) :
    (q ^ min a b)^2 ≤ q^a * q^b * (x ^ gap a b)^2 := by
  have he : a+b = 2*min a b + gap a b := by unfold gap; omega
  rw [← pow_mul,mul_comm (min a b),← pow_add,he,pow_add,mul_assoc,
    ← pow_mul x,mul_comm (gap a b),pow_mul x,← mul_pow]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)

variable {n m d : ℕ}

private theorem expand (hn : 0 < n) (hd : d ∣ n) :
    (d:ℚ) = ∏ p : n.primeFactors, (p.val : ℚ) ^ d.factorization p.val := by
  have hpos := Nat.pos_of_dvd_of_pos hd hn
  have h : d = ∏ p ∈ n.primeFactors, p ^ d.factorization p := by
    apply (Nat.prod_primeFactors_pow_factorization hpos.ne').trans
    apply prod_subset (Nat.primeFactors_mono hd hn.ne')
    intro p hp hpd
    rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ p ∣ d from fun he =>
      hpd ((Nat.prime_of_mem_primeFactors hp).mem_primeFactors he hpos.ne')),pow_zero]
  have he := congrArg (Nat.cast : ℕ → ℚ) h
  rw [Nat.cast_prod] at he
  simpa only [Nat.cast_pow,Finset.attach_eq_univ] using
    he.trans (prod_attach n.primeFactors (fun p => ((p ^ d.factorization p : ℕ) : ℚ))).symm

theorem entry (hn : 0 < n) (hm : m ∣ n) (hd : d ∣ n)
    (x : ℕ → ℚ) (hx : ∀ p ∈ n.primeFactors, 0 ≤ x p ∧ 1 ≤ (p:ℚ)*(x p)^2)
    {s : ℚ} (_hs : 0 ≤ s) (h : s^2 * m ≤ (d:ℚ)) :
    s * ((d.gcd m : ℚ) / d) ≤ ∏ p : n.primeFactors,
      x p.val ^ gap (m.factorization p.val) (d.factorization p.val) := by
  have mp := Nat.pos_of_dvd_of_pos hm hn
  have dp := Nat.pos_of_dvd_of_pos hd hn
  let w := ∏ p : n.primeFactors, x p.val ^ gap (m.factorization p.val) (d.factorization p.val)
  have hw : 0 ≤ w := prod_nonneg (fun p _ => pow_nonneg (hx p.val p.property).1 _)
  have hc : (d.gcd m : ℚ)^2 ≤ (m : ℚ) * d * w^2 := by
    unfold w
    rw [expand hn ((Nat.gcd_dvd_left d m).trans hd),expand hn hm,expand hn hd,
      ← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => sq_nonneg _) ?_
    intro p _
    rw [Nat.factorization_gcd dp.ne' mp.ne',Finsupp.inf_apply,inf_comm]
    exact scale (Nat.cast_nonneg _) (hx p.val p.property).2 _ _
  have hc' : (s * (d.gcd m : ℚ))^2 ≤ (w*d)^2 := by
    rw [mul_pow,mul_pow]
    calc
      _ ≤ s^2 * ((m:ℚ)*d*w^2) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = (s^2*m) * (d*w^2) := by ring
      _ ≤ (d:ℚ) * (d*w^2) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (d:ℚ))]
  change _ ≤ w * d
  exact le_of_sq_le_sq hc' (by positivity)

theorem estimate (hn : 0 < n) (hm : m ∣ n) (D : Finset ℕ)
    (x : ℕ → ℚ) (hx : ∀ p ∈ n.primeFactors, 0 ≤ x p ∧ x p < 1 ∧ 1 ≤ (p:ℚ)*(x p)^2)
    {s : ℚ} (hs : 0 ≤ s)
    (hd : ∀ d ∈ D, d ∣ n ∧ s^2 * m ≤ (d:ℚ)) :
    s * (∑ d ∈ D, (d.gcd m : ℚ) / d) ≤ ∏ p ∈ n.primeFactors, (1+x p)/(1-x p) := by
  classical
  let V (d : ℕ) (p : n.primeFactors) := d.factorization p.val
  let T (p : n.primeFactors) := range (n.factorization p.val + 1)
  let f (p : n.primeFactors) (j : ℕ) := x p.val ^ gap (V m p) j
  have hp (p : n.primeFactors) (j : ℕ) : 0 ≤ f p j := pow_nonneg (hx p.val p.property).1 _
  have hi : Set.InjOn V D := by
    intro a ha b hb he
    have hu := expand hn (hd a ha).1
    have hv := expand hn (hd b hb).1
    change (a:ℚ) = ∏ p : n.primeFactors, (p.val:ℚ) ^ V a p at hu
    rw [he] at hu
    exact Nat.cast_injective (R := ℚ) (hu.trans hv.symm)
  have ht : D.image V ⊆ Fintype.piFinset T := by
    intro v hv
    obtain ⟨d,h,rfl⟩ := mem_image.mp hv
    exact Fintype.mem_piFinset.mpr fun p => mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (hd d h).1 hn).ne' hn.ne').mpr
        (hd d h).1 p.val))
  rw [mul_sum]
  calc
    _ ≤ ∑ v ∈ Fintype.piFinset T, ∏ p, f p (v p) := by
      exact sum_le_sum_of_injOn V hi ht (fun d h =>
        entry hn hm (hd d h).1 x (fun p hp => ⟨(hx p hp).1,(hx p hp).2.2⟩) hs (hd d h).2)
        (fun v _ _ => prod_nonneg fun p _ => hp p (v p))
    _ = ∏ p, ∑ j ∈ T p, f p j := (prod_univ_sum T f).symm
    _ ≤ ∏ p : n.primeFactors, (1+x p.val)/(1-x p.val) := by
      refine prod_le_prod₀ (fun p _ => sum_nonneg fun j _ => hp p j) fun p _ =>
        row (hx p.val p.property).1 (hx p.val p.property).2.1 ?_
      exact (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos hm hn).ne' hn.ne').mpr hm p.val
    _ = _ := by simpa only [attach_eq_univ] using prod_attach n.primeFactors (fun p => (1+x p)/(1-x p))

end HerzogSchonheim.DivisorRow
