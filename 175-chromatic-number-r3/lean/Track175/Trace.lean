module

public import Track175.ShellData
public import Track175.Residual.All

@[expose] public section

/-! Transfer from the upper triangles used by fraction-free elimination
to a sum over all ordered pairs of indices. -/
namespace Track175.ScalarBook
open Elimination Gram Words
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def squareRows : ℕ → Rows → Bool
  | 0, [] => true
  | n+1, r::rs => decide (r.length = n+1) && squareRows n rs
  | _, _ => false

theorem rowAt_symm (M : Rows) (i j : ℕ) : rowAt M i j = rowAt M j i := by
  simp only [rowAt,min_comm i j,max_comm i j]

theorem rowAt_next (r : List ℤ) (M : Rows) (i j : ℕ) :
    rowAt (r::M) (i+1) (j+1) = rowAt M i j := by
  simp only [rowAt,show min (i+1) (j+1) = min i j + 1 by omega,
    show max (i+1) (j+1) = max i j + 1 by omega,Nat.succ_sub_succ_eq_sub,
    List.getElem?_cons_succ]

theorem rowAt_zero (a : ℤ) (r : List ℤ) (M : Rows) (i : ℕ) :
    rowAt ((a::r)::M) 0 (i+1) = r[i]?.getD 0 := by simp [rowAt]

theorem degree_shape (l : ℕ) :
    squareRows (if l < 135 then 20 else 19) (degreeMatrix l) = true := by
  split
  · rename_i h
    have hh : (List.range 135).all (fun n => squareRows 20 (degreeMatrix n)) = true :=
      by decide +kernel
    exact List.all_eq_true.mp hh l (List.mem_range.mpr h)
  · rename_i h
    rw [degreeMatrix,ite_eq_right h,parityMatrix]
    split <;> decide +kernel

theorem constant_shape (l : ℕ) : squareRows 18 (constantPart l) = true := by
  by_cases h : l < 135
  · have hh : (List.range 135).all (fun n => squareRows 18 (constantPart n)) = true :=
      by decide +kernel
    exact List.all_eq_true.mp hh l (List.mem_range.mpr h)
  · rw [constantPart,degreeMatrix,ite_eq_right h,parityMatrix,subtractAt,ite_eq_right (by omega : l ≠ 0)]
    split <;> decide +kernel

noncomputable section

abbrev Form := ℕ → ℕ → ℝ

def trace (n : ℕ) (M : Rows) (G : Form) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (rowAt M i j : ℝ) * G i j

def rankOne (x : Vector) : Form := fun i j => x i*x j

theorem dot_sum (r : List ℤ) (x : Vector) :
    dot r x = ∑ i ∈ Finset.range r.length, (r[i]?.getD 0:ℤ)*x i := by
  induction r generalizing x with
  | nil => simp [dot]
  | cons a r ih =>
    rw [List.length_cons,Finset.sum_range_succ',dot,ih]
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,drop]
    ring

theorem trace_rank {n : ℕ} {M : Rows} (h : squareRows n M) (x : Vector) :
    trace n M (rankOne x) = quad M x := by
  induction n generalizing M x with
  | zero =>
    cases M with
    | nil => simp [trace,quad]
    | cons => simp [squareRows] at h
  | succ n ih =>
    cases M with
    | nil => simp [squareRows] at h
    | cons r rs =>
      cases r with
      | nil => simp [squareRows] at h
      | cons a v =>
        simp only [squareRows,Bool.and_eq_true,decide_eq_true_eq,List.length_cons,
          Nat.succ.injEq] at h
        have h0 : rowAt ((a::v)::rs) 0 0 = a := by simp [rowAt]
        have h1 (i : ℕ) : rowAt ((a::v)::rs) (i+1) 0 = v[i]?.getD 0 := by
          rw [rowAt_symm,rowAt_zero]
        rw [trace,Finset.sum_range_succ',quad,← ih h.2,dot_sum,h.1]
        simp only [Finset.sum_range_succ',Finset.sum_add_distrib,rankOne,rowAt_next,h0,h1,
          rowAt_zero,trace,drop]
        have hh : (∑ i ∈ Finset.range n, (v[i]?.getD 0:ℤ)*(x (i+1)*x 0)) =
            x 0 * (∑ i ∈ Finset.range n, (v[i]?.getD 0:ℤ)*x (i+1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        have hk : (∑ i ∈ Finset.range n, (v[i]?.getD 0:ℤ)*(x 0*x (i+1))) =
            x 0 * (∑ i ∈ Finset.range n, (v[i]?.getD 0:ℤ)*x (i+1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hh,hk]
        ring

end
end Track175.ScalarBook
