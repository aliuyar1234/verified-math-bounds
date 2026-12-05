import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section

open scoped BigOperators
open Finset

namespace Polya

/-- Coordinate squared moduli, summed over Cartesian directions. The first
index type is the low spectrum, and the second is the complementary spectrum.
The two series hypotheses are the coordinate sum rules after splitting off
the finite low part. All masses use unit normalization. -/
structure Coordinates (I J : Type*) [Fintype I] where
  dim : ℕ
  x : I → ℝ
  y : J → ℝ
  low : I → I → ℝ
  high : I → J → ℝ
  xpos : ∀ i, 0 ≤ x i
  xle : ∀ i, x i ≤ 1
  yle : ∀ j, 1 ≤ y j
  lowPos : ∀ i j, 0 ≤ low i j
  highPos : ∀ i j, 0 ≤ high i j
  symm : ∀ i j, low i j = low j i
  first : ∀ i, HasSum (fun j => (y j - x i) * high i j)
    (dim - ∑ l, (x l - x i) * low i l)
  second : ∀ i, HasSum (fun j => (y j - x i)^2 * high i j)
    (4 * x i - ∑ l, (x l - x i)^2 * low i l)

namespace Coordinates
variable {I J : Type*} [Fintype I] (d : Coordinates I J)

def m (q : ℝ → ℝ) := ∑ i, q (d.x i)
def weight (i l : I) := (d.x l - d.x i)^2 * d.low i l / 4
def K (q : ℝ → ℝ → ℝ) := ∑ i, ∑ l, q (d.x i) (d.x l) * d.weight i l
noncomputable def T (q : ℝ → ℝ) :=
  ∑ i, q (d.x i) * ∑' j, (d.y j - d.x i) * d.high i j
noncomputable def U (q : ℝ → ℝ) :=
  ∑ i, q (d.x i) * ∑' j, (d.y j - 1) * (d.y j - d.x i) * d.high i j

private theorem swap (F : I → I → ℝ) :
    (∑ i, ∑ l, F i l) = ∑ i, ∑ l, F l i := Finset.sum_comm

/-- The diagonal values of the divided difference are immaterial. -/
theorem weighted_coordinate_T (q : ℝ → ℝ) (dq : ℝ → ℝ → ℝ)
    (hd : ∀ x y, q x - q y = (x - y) * dq x y) :
    d.T q = d.dim * d.m q + 2 * d.K dq := by
  let F (i l : I) := q (d.x i) * ((d.x l - d.x i) * d.low i l)
  have pair (i l : I) : F i l + F l i = -4 * (dq (d.x i) (d.x l) * d.weight i l) := by
    unfold F weight
    rw [← d.symm i l]
    linear_combination (d.x l - d.x i) * d.low i l * hd (d.x i) (d.x l)
  have comb : (∑ i, ∑ l, (F i l + F l i)) =
      -4 * d.K dq := by
    simp only [pair, K, Finset.mul_sum]
  simp only [Finset.sum_add_distrib] at comb
  rw [← swap F] at comb
  unfold T m
  simp only [(d.first _).tsum_eq, mul_sub, Finset.mul_sum]
  simp_rw [mul_comm (q _) (d.dim : ℝ)]
  rw [Finset.sum_sub_distrib]
  change _ - (∑ i, ∑ l, F i l) = _
  linarith

private theorem second_tail (i : I) : HasSum
    (fun j => (d.y j - 1) * (d.y j - d.x i) * d.high i j)
    ((4 * d.x i - ∑ l, (d.x l - d.x i)^2 * d.low i l) -
      (1 - d.x i) * ((d.dim : ℝ) - ∑ l, (d.x l - d.x i) * d.low i l)) := by
  convert (d.second i).sub ((d.first i).mul_left (1 - d.x i)) using 1
  ext j
  ring

theorem weighted_coordinate_U (q : ℝ → ℝ) :
    d.U q = 4 * (d.m (fun x => x*q x) - d.K (fun x _ => q x)) -
      d.T (fun x => (1-x)*q x) := by
  unfold U m K T
  simp_rw [(d.second_tail _).tsum_eq, (d.first _).tsum_eq]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [weight, mul_sub, Finset.mul_sum]
  ring_nf

theorem T_nonneg (q : ℝ → ℝ) (hq : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ q x) : 0 ≤ d.T q :=
  sum_nonneg fun i _ => mul_nonneg (hq _ (d.xpos i) (d.xle i))
    (tsum_nonneg fun j => mul_nonneg (sub_nonneg.mpr ((d.xle i).trans (d.yle j))) (d.highPos i j))

theorem U_nonneg (q : ℝ → ℝ) (hq : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ q x) : 0 ≤ d.U q :=
  sum_nonneg fun i _ => mul_nonneg (hq _ (d.xpos i) (d.xle i))
    (tsum_nonneg fun j => mul_nonneg (mul_nonneg (sub_nonneg.mpr (d.yle j))
      (sub_nonneg.mpr ((d.xle i).trans (d.yle j)))) (d.highPos i j))

theorem K_swap (f : ℝ → ℝ → ℝ) :
    d.K (fun x y => f y x) = d.K f := by
  unfold K
  rw [swap (fun i l => f (d.x l) (d.x i) * d.weight i l)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  unfold weight
  rw [d.symm l i]
  ring

private theorem K_sub (a b : ℝ → ℝ → ℝ) :
    d.K (fun x y => a x y - b x y) = d.K a - d.K b := by
  simp [K, sub_mul, Finset.sum_sub_distrib]

private theorem K_const_mul (c : ℝ) (a : ℝ → ℝ → ℝ) :
    d.K (fun x y => c * a x y) = c * d.K a := by
  simp [K, Finset.mul_sum, mul_assoc]

theorem two_trB_le :
    2 * d.K (fun _ _ => 1) ≤ d.dim * d.m (fun x => 1-x) := by
  have ht := d.T_nonneg (fun x => 1-x) (by intros; linarith)
  rw [d.weighted_coordinate_T _ (fun _ _ => (-1) * 1) (by intros; ring),
    d.K_const_mul] at ht
  linarith

theorem weighted_trHB_upper :
    4 * d.K (fun x _ => x) - 2 * d.K (fun _ _ => 1) ≤
      d.dim * d.m (fun x => x*(1-x)) := by
  have ht := d.T_nonneg (fun x => x*(1-x)) (by intro x h h'; exact mul_nonneg h (by linarith))
  rw [d.weighted_coordinate_T _ (fun x y => (1-x)-y) (by intros; ring), d.K_sub, d.K_sub,
    d.K_swap (fun x _ => x)] at ht
  linarith

theorem weighted_trHB_lower :
    4 * d.K (fun _ _ => 1) - 4 * d.K (fun x _ => x) ≤
      d.dim * d.m (fun x => (1-x)^2) := by
  have ht := d.T_nonneg (fun x => (1-x)^2) (fun x _ _ => sq_nonneg _)
  rw [d.weighted_coordinate_T _ (fun x y => (x - 2*1) - (-1)*y) (by intros; ring),
    d.K_sub, d.K_sub, d.K_const_mul, d.K_const_mul, d.K_swap (fun x _ => x)] at ht
  linarith

/-- Divided differences of powers, including the derivative on the diagonal. -/
def powDiff : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | b+1, x, y => x^b + y * powDiff b x y

theorem power_difference (b : ℕ) (x y : ℝ) :
    x^b - y^b = (x-y)*powDiff b x y := by
  induction b with
  | zero => simp [powDiff]
  | succ b ih =>
    simp only [powDiff, pow_succ]
    linear_combination y * ih

theorem power_difference_nonneg (b : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ powDiff b x y := by
  induction b with
  | zero => rfl
  | succ b ih => exact add_nonneg (pow_nonneg hx _) (mul_nonneg hy ih)

theorem corrected_yang (b : ℕ) :
    d.dim * d.m (fun x => x^b*(1-x)^2) -
      4*d.m (fun x => x^(b+1)*(1-x)) ≤
      -2 * d.K (fun x y => (1-x)*(1-y)*powDiff b x y) ∧
    -2 * d.K (fun x y => (1-x)*(1-y)*powDiff b x y) ≤ 0 := by
  let a := fun x : ℝ => x^b*(1-x)
  let corr := fun x y : ℝ => (1-x)*(1-y)*powDiff b x y
  have ht := d.U_nonneg a (by intro x hx h1; exact mul_nonneg (pow_nonneg hx _) (by linarith))
  rw [d.weighted_coordinate_U, d.weighted_coordinate_T _ (fun x y => (corr x y - a x) - a y)
    (by intro x y; dsimp [a,corr]; linear_combination (1-x)*(1-y)* power_difference b x y),
    d.K_sub, d.K_sub, d.K_swap (fun x _ => a x)] at ht
  have h1 : (fun x => (1-x)*a x) = fun x => x^b*(1-x)^2 := by funext x; dsimp [a]; ring
  have h2 : (fun x => x*a x) = fun x => x^(b+1)*(1-x) := by
    funext x; dsimp [a]; rw [pow_succ]; ring
  rw [h1,h2] at ht
  have hn : 0 ≤ d.K corr := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (d.xle i)) (sub_nonneg.mpr (d.xle j)))
      (power_difference_nonneg _ (d.xpos _) (d.xpos _)))
      (div_nonneg (mul_nonneg (sq_nonneg _) (d.lowPos _ _)) (by norm_num))
  change _ ≤ -2 * d.K corr ∧ -2 * d.K corr ≤ 0
  constructor <;> linarith

end Coordinates
end Polya
