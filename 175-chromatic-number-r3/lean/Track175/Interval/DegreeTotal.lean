module

public import Track175.Interval.DegreeValue
public import Track175.Interval.Dot

@[expose] public section

namespace Track175.Interval.Exact
open Finset ScalarBook Record
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem total_range (y k : ℕ) (as : List ℕ) :
    total (y >>> (192*(m*k))) as = ∑ l ∈ range as.length,
      part (tile y (k+l)) (as[l]?.getD 0) := by
  induction as generalizing k with
  | nil => simp [total]
  | cons a as ih =>
    rw [total,List.length_cons,sum_range_succ',← Nat.shiftRight_add,
      show 192*(m*k)+192*m = 192*(m*(k+1)) by ring,ih]
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ rfl
    apply sum_congr rfl
    intro l _
    rw [show k+(l+1) = k+1+l by omega]
    rfl

theorem total_eq {k s c y : ℕ} (ht : shellCheck k s c y) :
    total y matrices = ∑ l ∈ range 135, ∑ j ∈ range 20, ∑ i ∈ range 20,
      net l i j * entry y l (20-i) * entry y l (20-j) := by
  have he := total_range y 0 matrices
  simp only [mul_zero,Nat.shiftRight_zero,zero_add,matrices_len] at he
  rw [he]
  exact sum_congr rfl fun _ hl => part_form ht (mem_range.mp hl)

theorem total_real {k s c y : ℕ} (ht : shellCheck k s c y) :
    (total y matrices:ℝ) = addUp (addUp (addUp (amount y))) shellChunks * (T:ℝ)^2 := by
  rw [total_eq ht,amount_all]
  push_cast
  simp only [Finset.sum_mul]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [form,approx,approx]
  have ht' : (0:ℝ) < T := by norm_num [T]
  field_simp

end Track175.Interval.Exact
