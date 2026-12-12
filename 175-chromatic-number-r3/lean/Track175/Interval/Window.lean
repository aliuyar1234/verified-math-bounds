module

public import Track175.Interval.Interpolation
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! Equispaced interpolation with 48 samples to either side. The
full error is below 75000 in certificate units on the central cell. -/
noncomputable section
namespace Track175.Interval
open Real Polynomial Set Lagrange
set_option maxHeartbeats 850000

def nodes (x : ℝ) (m : ℕ) (i : Fin (m+m)) := x + ((i.val:ℝ)+1-m)/2

theorem nodes_injective (x : ℝ) (m : ℕ) : Function.Injective (nodes x m) := by
  intro i j h
  apply Fin.ext
  unfold nodes at h
  exact_mod_cast (show (i.val:ℝ) = j.val by linarith)

theorem half_product (m : ℕ) :
    (∏ i ∈ Finset.range m, ((i:ℝ)+1)/2) = (m.factorial:ℝ)/2^m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,Nat.factorial_succ,pow_succ]
    push_cast
    ring

theorem product_bound (x : ℝ) (m : ℕ) {t : ℝ} (ht : x ≤ t) (hu : t ≤ x+1/2) :
    |(nodal Finset.univ (nodes x m)).eval t| ≤ ((m.factorial:ℝ)/2^m)^2 := by
  let f (i : ℕ) := |t - (x + ((i:ℝ)+1-m)/2)|
  rw [eval_nodal,Finset.abs_prod]
  change (∏ i : Fin (m+m), f i.val) ≤ _
  rw [Fin.prod_univ_eq_prod_range f,Finset.prod_range_add,
    ← Finset.prod_range_reflect f m,← half_product,sq]
  apply mul_le_mul
  · apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro i hi
    have hh := Finset.mem_range.mp hi
    unfold f
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  · apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro i _
    unfold f
    rw [Nat.cast_add,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  · exact Finset.prod_nonneg (fun _ _ => by positivity)

theorem intercept (x : ℝ) {t : ℝ} (ht : x ≤ t) (hu : t ≤ x+1/2) :
    |Record.witness t - (poly (nodes x 48) Record.witness).eval t| ≤ 75000 := by
  refine (interpolation (nodes_injective x 48) t).trans ?_
  unfold debit
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (product_bound x 48 ht hu) (by positivity)) (by positivity))
      (by positivity)).trans ?_
  have h : (48+48).factorial =
      991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000 := by decide +kernel
  have h' : (48:ℕ).factorial = 12413915592536072670862289047373375038521486354677760000000000 := by decide +kernel
  rw [h,h']
  norm_num

end Track175.Interval
