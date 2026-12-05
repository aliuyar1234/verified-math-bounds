import Hadwiger.Frame
import Hadwiger.Contacts

open Set Matrix
open scoped Matrix

namespace Hadwiger

/-- Two sharp contacts at the ends of a full chord give a nontrivial
segment in the width polar through its coordinate functional. -/
theorem opposite_not_both_sharp {K : Set Row} (hcube : K ⊆ Cube 1) {i : Fin 4} {a : Row}
    (ha : a ∈ K) (hb : a + Pi.single i 1 ∈ K)
    (hext : Pi.single i 1 ∈ (widthPolar K).extremePoints ℝ) :
    ¬ (Sharp K a i ∧ Sharp K (a + Pi.single i 1) i) := by
  rintro ⟨⟨s,hs,hsK⟩, ⟨t,ht,htK⟩⟩
  let b := a + Pi.single i 1
  have ha0 : a i = 0 := by
    have hu := (hcube hb i).2
    simp at hu
    exact le_antisymm hu (hcube ha i).1
  have hb1 : b i = 1 := by simp [b,ha0]
  obtain ⟨j,hji⟩ := exists_ne i
  have hbj : b j = a j := by simp [b,hji]
  let e := min s t
  have he : 0 < e := lt_min hs ht
  have bound (x : Row) (hx : x ∈ K) (y : Row) (hy : y ∈ K) :
      e * |x j - y j| ≤ 1 - x i + y i := by
    have hx' := htK x hx
    change t * ‖x - b‖ ≤ |x i - b i| at hx'
    rw [hb1, abs_of_nonpos (sub_nonpos.mpr (hcube hx i).2)] at hx'
    have hy' := hsK y hy
    rw [ha0, sub_zero,abs_of_nonneg (hcube hy i).1] at hy'
    have hu : e * |x j-b j| ≤ 1-x i :=
      (mul_le_mul (min_le_right s t) (norm_le_pi_norm (x-b) j) (abs_nonneg _) ht.le).trans (by linarith)
    have hl : e * |y j-a j| ≤ y i :=
      (mul_le_mul (min_le_left s t) (norm_le_pi_norm (y-a) j) (abs_nonneg _) hs.le).trans hy'
    have hab := abs_sub_le (x j) (b j) (y j)
    rw [hbj, abs_sub_comm (a j) (y j)] at hab
    rw [hbj] at hu
    calc
      _ ≤ e * (|x j-a j|+|y j-a j|) := mul_le_mul_of_nonneg_left hab he.le
      _ ≤ _ := by linarith
  let p : Row := Pi.single i 1 + Pi.single j e
  let q : Row := Pi.single i 1 - Pi.single j e
  have hp : p ∈ widthPolar K := by
    intro x hx y hy
    have h := (mul_le_mul_of_nonneg_left (le_abs_self (x j-y j)) he.le).trans (bound x hx y hy)
    simp [p,add_dotProduct,single_dotProduct]
    linarith
  have hq : q ∈ widthPolar K := by
    intro x hx y hy
    have h := (mul_le_mul_of_nonneg_left (neg_le_abs (x j-y j)) he.le).trans (bound x hx y hy)
    simp [q,sub_dotProduct,single_dotProduct]
    linarith
  have eq := hext.2 hp hq (show Pi.single i 1 ∈ openSegment ℝ p q from by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext k
    change (1/2 : ℝ) * ((Pi.single i 1 : Row) k + (Pi.single j e : Row) k) +
      (1/2 : ℝ) * ((Pi.single i 1 : Row) k - (Pi.single j e : Row) k) = (Pi.single i 1 : Row) k
    ring)
  have hj := congrFun eq j
  simp [p,hji] at hj
  exact he.ne' hj

end Hadwiger
