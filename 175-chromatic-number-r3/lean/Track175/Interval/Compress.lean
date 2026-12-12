module

public import Track175.Interval.Pack
public import Track175.Interval.Lanes
public import Mathlib.Algebra.BigOperators.ModEq

@[expose] public section

namespace Track175.Interval.Exact
open Words Finset
set_option maxHeartbeats 600000
set_option exponentiation.threshold 5000

theorem mask_split (x y : ℕ) :
    x &&& (B-1+B^22*y) = digit x 0 + B^22*((x/B^22) &&& y) := by
  have ht : B-1 < B^22 := by decide
  have h₁ (u v : ℕ) : (u &&& v) % B^22 = (u%B^22) &&& (v%B^22) := by
    rw [B,← pow_mul,Nat.and_mod_two_pow]
  have h₂ (u v : ℕ) : (u &&& v) / B^22 = (u/B^22) &&& (v/B^22) := by
    rw [B,← pow_mul,Nat.and_div_two_pow]
  rw [← Nat.mod_add_div (x &&& _) (B^22),h₁,h₂,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ht,Nat.add_mul_div_left _ _ (by have := pos; positivity),
    Nat.div_eq_of_lt ht,zero_add,show (x%B^22 &&& (B-1)) = x%B^22%2^192 from Nat.and_two_pow_sub_one_eq_mod _ 192,
    show (2:ℕ)^192 = B from rfl, Nat.mod_mod_of_dvd _ (dvd_pow_self B (by decide))]
  simp [digit]

theorem masked (n x : ℕ) : x &&& fieldMask (stripesOf 22 n) =
    ∑ i ∈ range n, digit x (22*i) * (B^22)^i := by
  induction n generalizing x with
  | zero => simp [stripesOf,fieldMask]
  | succ n ih =>
    rw [fieldMask,repeated_succ _ _ (by decide),mul_add,mul_one,mul_left_comm (B-1),
      mask_split, ← fieldMask,ih,sum_range_succ', mul_sum]
    simp only [mul_zero,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    have hd : digit (x/B^22) (22*i) = digit x (22*(i+1)) := by
      rw [digit,digit,Nat.div_div_eq_div_mul,← pow_add]
      ring_nf
    rw [hd,pow_succ]
    ring

theorem compressed (x : ℕ) (h : ∀ i < m, digit x (22*i) ≤ 2^120) :
    (x &&& mulMask m) % (B^m-1) = pack m (fun i => digit x (22*i)) := by
  have ht : B^22 ≡ B [MOD B^m-1] := by decide +kernel
  have he : x &&& mulMask m ≡ pack m (fun i => digit x (22*i)) [MOD B^m-1] := by
    change x &&& fieldMask (stripesOf 22 m) ≡ _ [MOD B^m-1]
    rw [masked,pack]
    exact Nat.ModEq.sum fun i _ => (ht.pow i).mul_left _
  apply Eq.trans he
  exact Nat.mod_eq_of_lt ((pack_bound h).trans_lt (by decide +kernel))

theorem scalar_sum {x : ℕ} (hx : x < B^m) (h : ∀ i < m, digit x i ≤ 2^65) :
    x % (B-1) = ∑ i ∈ range m, digit x i := by
  have ht : B ≡ 1 [MOD B-1] := by decide
  have he : x ≡ ∑ i ∈ range m, digit x i [MOD B-1] := by
    conv_lhs => rw [← pack_eq hx]
    apply Nat.ModEq.sum
    intro i _
    simpa using (ht.pow i).mul_left (digit x i)
  apply Eq.trans he
  apply Nat.mod_eq_of_lt
  exact (sum_le_sum (s := range m) (g := fun _ => 2^65)
    (fun _ hi => h _ (mem_range.mp hi))).trans_lt (by rw [sum_const,card_range]; decide)

theorem dot_first {A x j : ℕ} (hx : x < B^m) (hd : ∀ i < m, digit x i ≤ 2^65)
    (ha : ∀ i ≤ 460, digit A i ≤ 2^49) (hj : j < m) :
    digit ((A*x) >>> (192*(m-1))) (22*j) =
      ∑ i ∈ range m, digit A (i+22*j) * digit x (20-i) := by
  rw [digit_drop,convolution (a := 2^49) (b := 2^65)
    (by unfold m; omega) hx (fun i hi => ha _ (by unfold m at *; omega)) hd (by decide)]
  rw [← sum_range_reflect (fun i => digit A (i+22*j) * digit x (20-i)) m]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show m-1+22*j-i = m-1-i+22*j by unfold m at *; omega,
    show 20-(m-1-i) = i by unfold m at *; omega]

theorem dot_eq {A x : ℕ} (hx : x < B^m) (hd : ∀ i < m, digit x i ≤ 2^65)
    (ha : ∀ i ≤ 460, digit A i ≤ 2^49) :
    dot m x A = ∑ j ∈ range m, (∑ i ∈ range m, digit A (i+22*j) * digit x (20-i)) *
      digit x (20-j) := by
  let z := (A*x) >>> (192*(m-1))
  let f := fun j => digit z (22*j)
  have hh : ∀ i < m, f i ≤ 2^120 := by
    intro j hj
    unfold f z
    rw [dot_first hx hd ha hj]
    calc
      _ ≤ ∑ _i ∈ range m, 2^49*2^65 := by
        apply sum_le_sum
        intro i hi
        have := mem_range.mp hi
        exact Nat.mul_le_mul (ha _ (by unfold m at *; omega)) (hd _ (by unfold m at *; omega))
      _ ≤ 2^120 := by rw [sum_const,card_range]; decide
  have hb : ∀ i < m, f i < B := fun i hi => (hh i hi).trans_lt (by decide)
  have hc : ∀ i ≤ m-1, digit (pack m f) i ≤ 2^120 := by
    intro i hi
    have hu : i < m := by unfold m at *; omega
    rw [digit_pack hb hu]
    exact hh i hu
  change read (((z &&& mulMask m) % (B^m-1))*x) (m-1) = _
  rw [read_eq,compressed z hh,convolution (by decide : m ≤ m-1+1) hx hc hd (by decide)]
  rw [← sum_range_reflect (fun j => (∑ i ∈ range m, digit A (i+22*j) * digit x (20-i)) *
    digit x (20-j)) m]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  have hu : m-1-j < m := by unfold m at *; omega
  rw [digit_pack hb hu,show 20-(m-1-j) = j by unfold m at *; omega]
  exact congrArg (· * digit x j) (dot_first hx hd ha hu)

end Track175.Interval.Exact
