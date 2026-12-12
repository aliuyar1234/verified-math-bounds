module

public import Track175.Residual.Entries
public import Track175.Residual.Dominance
public import Track175.Residual.Expansion

@[expose] public section

namespace Track175.Words
open Elimination Gram
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def subtractAt (l : ℕ) := if l = 0 then covariance else zeroRows
def diagAt (i : ℕ) := 2*S*diagonal[i]?.getD 0
def readAt (l : ℕ) (p : Prefix) := if l < 1200 then p.read l else p.base l

theorem rowCount : table.length = 18 := by decide +kernel

theorem matrix_shape (l : ℕ) : shape 0 (degreeMatrix l) (subtractAt l) table := by
  by_cases h : l < 135
  · have hs : (List.range 135).all (fun n =>
        shape 0 (degreeMatrix n) (subtractAt n) table) = true := by decide +kernel
    exact List.all_eq_true.mp hs l (List.mem_range.mpr h)
  · rw [degreeMatrix, ite_eq_right h, subtractAt, ite_eq_right (by omega), parityMatrix]
    split <;> decide +kernel

noncomputable section

/-- The diagonal shift and the leading shell blocks in units of 2S. -/
def constantPart (l : ℕ) : Rows :=
  matrix (fun _ => 0) (degreeMatrix l) (subtractAt l) (diagList diagAt 0 18) leads

def exactTerm (l : ℕ) (x : Vector) (c : Entry) : ℝ :=
  2 * c.exact l * x c.i * x c.j

/-- Full residual form in the same units as constantPart, using the
real Legendre polynomial at the exact cosine of each linked triangle. -/
def residual (l : ℕ) (x : Vector) : ℝ :=
  quad (constantPart l) x + (entries.map (exactTerm l x)).sum

def lower (l : ℕ) := if l < 1200 then lowMatrix l else highMatrix l

theorem lower_identity (l : ℕ) :
    lower l = matrix (readAt l) (degreeMatrix l) (subtractAt l)
      (diagList (fun i => diagAt i - rowBudget l i) 0 18) leads := by
  rcases lt_or_ge l 1200 with h|h
  · have he : diagList (fun i => diagAt i - errAt i) 0 18 =
        List.zipWith (fun g e => 2*S*g-2^54*e) diagonal errors := by decide +kernel
    simp only [lower, show readAt l = fun p => p.read l by funext p; simp [readAt,h], rowBudget, ite_eq_left h, he, lowMatrix, subtractAt]
  · have he : diagList (fun i => diagAt i - capAt i) 0 18 =
        List.zipWith (fun g e => S*(2*g-e)) diagonal budgets := by decide +kernel
    simp only [lower, show readAt l = fun p => p.base l by funext p; simp [readAt,not_lt.mpr h], rowBudget, ite_eq_right (not_lt.mpr h), he, highMatrix,
      degreeMatrix, ite_eq_right (by omega : ¬ l < 135), subtractAt, ite_eq_right (by omega : l ≠ 0)]

theorem expand_form (l : ℕ) (x : Vector) (r : Prefix → ℤ) (f : ℕ → ℤ) :
    quad (matrix r (degreeMatrix l) (subtractAt l) (diagList f 0 18) leads) x =
    quad (matrix (fun _ => 0) (degreeMatrix l) (subtractAt l)
      (diagList (fun _ => 0) 0 18) leads) x +
      (∑ k ∈ Finset.range 18, (f k:ℝ)*x k^2) + (entries.map (summand r x)).sum := by
  have he := expansion (matrix_shape l) r f x
  rw [rowCount, prefix_agreement, show offset 0 x = x by funext i; simp [offset]] at he
  simpa only [zero_add, entries] using he

theorem correction_sum (l : ℕ) (x : Vector) (es : List Entry) :
    (es.map (exactTerm l x)).sum = (es.map (summand (readAt l) x)).sum +
      (es.map (adjustment l x)).sum := by
  induction es with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold exactTerm summand adjustment Entry.discrepancy readAt
    ring

theorem zero_terms (x : Vector) (es : List Entry) :
    (es.map (summand (fun _ => 0) x)).sum = 0 := by
  induction es with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [summand]

theorem residual_identity (l : ℕ) (x : Vector) :
    residual l x = quad (lower l) x +
      ((∑ k ∈ Finset.range 18, (rowBudget l k:ℝ)*x k^2) + (entries.map (adjustment l x)).sum) := by
  rw [residual, constantPart, lower_identity, expand_form, expand_form l x (readAt l),
      zero_terms, correction_sum]
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

end
end Track175.Words
