import Polya.Coordinates
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Polya
open Finset

private theorem sum_coordinate_series {I J : Type*} (s : Finset I) (a : I → J → ℝ)
    (b : I → ℝ) (h : ∀ i, HasSum (a i) (b i)) :
    HasSum (fun l => ∑ i ∈ s, a i l) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasSum_zero (β := J) (α := ℝ))
  | insert i s hi ih => simpa [hi] using (h i).add ih

/-- Coordinate-by-coordinate form of the two Parseval rules. Here X is
the low block and Y the high block of the coordinate multiplication
matrix. The only total used for derivative norms is the energy identity. -/
def coordinates_of_rules {I J : Type*} [Fintype I] (n : ℕ) (x : I → ℝ) (y : J → ℝ)
    (X : Fin n → I → I → ℂ) (Y : Fin n → I → J → ℂ) (energy : Fin n → I → ℝ)
    (xp : ∀ i, 0≤x i) (xl : ∀ i, x i≤1) (yp : ∀ l, 1≤y l)
    (sym : ∀ j i l, ‖X j i l‖=‖X j l i‖)
    (kinetic : ∀ i, ∑ j, energy j i=x i)
    (first : ∀ j i, HasSum (fun l => (y l-x i)*‖Y j i l‖^2)
      (1-∑ l, (x l-x i)*‖X j i l‖^2))
    (second : ∀ j i, HasSum (fun l => (y l-x i)^2*‖Y j i l‖^2)
      (4*energy j i-∑ l, (x l-x i)^2*‖X j i l‖^2)) : Coordinates I J where
  dim := n
  x := x
  y := y
  low i l := ∑ j, ‖X j i l‖^2
  high i l := ∑ j, ‖Y j i l‖^2
  xpos := xp
  xle := xl
  yle := yp
  lowPos _ _ := sum_nonneg fun _ _ => sq_nonneg _
  highPos _ _ := sum_nonneg fun _ _ => sq_nonneg _
  symm i l := Finset.sum_congr rfl fun j _ => congrArg (·^2) (sym j i l)
  first i := by
    have h := sum_coordinate_series univ _ _ (fun j => first j i)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    rw [Finset.sum_comm (f:=fun (j:Fin n) (l:I) => (x l-x i)*‖X j i l‖^2)] at h
    simpa only [Finset.mul_sum] using h
  second i := by
    have h := sum_coordinate_series univ _ _ (fun j => second j i)
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,kinetic] at h
    rw [Finset.sum_comm (f:=fun (j:Fin n) (l:I) => (x l-x i)^2*‖X j i l‖^2)] at h
    simpa only [Finset.mul_sum] using h

/-- The third coordinate identity gives the exact compressed momentum
weights in the two-variable transition measure. -/
theorem coordinate_weight_of_pairings {I : Type*} [Fintype I] {n : ℕ}
    (x : I → ℝ) (X A : Fin n → I → I → ℂ)
    (h : ∀ j i l, (x l-x i)^2*‖X j i l‖^2 = 4*‖A j l i‖^2) (i l : I) :
    (x l-x i)^2*(∑ j, ‖X j i l‖^2)/4 = ∑ j, ‖A j l i‖^2 := by
  rw [div_eq_iff (by norm_num)]
  simp_rw [Finset.mul_sum,h,← Finset.mul_sum]
  ring

end Polya

