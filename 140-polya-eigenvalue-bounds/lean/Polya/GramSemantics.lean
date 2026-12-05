import Polya.GramReplay
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

noncomputable section
namespace Polya.GramReplay

/-- Pair the moment coordinates with coefficients in their declared order. -/
def evaluate : List ℝ → List ℝ → ℝ
  | a::as, x::xs => a*x + evaluate as xs
  | _, _ => 0

def quadraticEntry (row : Row) (u : ℕ → ℝ) : ℝ :=
  (row.map fun t => (t.2.2:ℝ)*u t.1*u t.2.1).sum

def IsPositive (M : MatrixForms) (x : List ℝ) : Prop :=
  ∀ u, 0 ≤ evaluate (M.map (quadraticEntry · u)) x

private theorem intFold (f : α → Int) (a : Int) (s : List α) :
    s.foldl (fun x t => x+f t) a = a+(s.map f).sum := by
  induction s generalizing a with
  | nil => simp
  | cons h t ih => simp [ih,add_assoc]

private def col (f : Factors) (i : ℕ) := f.cols[i]?.getD 0
private def shift (cols : List Nat) := cols.map (· / 18446744073709551616)
private theorem col_shift (cols : List Nat) (i : Nat) :
    ((shift cols)[i]?.getD 0) = (cols[i]?.getD 0)/18446744073709551616 := by
  unfold shift
  simp only [List.getElem?_map]
  cases cols[i]? <;> rfl

private theorem row_succ (n : ℕ) (cols : List Nat) (row : Row) :
    (((row.foldl (fun s t => s+t.2.2*dot (n+1)
      (cols[t.1]?.getD 0) (cols[t.2.1]?.getD 0)) 0):Int):ℝ) =
    quadraticEntry row (fun j => (entry (cols[j]?.getD 0):ℝ)) +
      (((row.foldl (fun s t => s+t.2.2*dot n
      ((shift cols)[t.1]?.getD 0) ((shift cols)[t.2.1]?.getD 0)) 0):Int):ℝ) := by
  simp only [intFold,zero_add,quadraticEntry,col_shift]
  induction row with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons,List.sum_cons, Int.cast_add,Int.cast_mul,dot] at *
    linarith

private theorem eval_succ (n : ℕ) (cols : List Nat) (M : MatrixForms) (x : List ℝ) :
    evaluate ((contract M ⟨n+1,cols⟩).map (fun i : Int => (i:ℝ))) x =
      evaluate (M.map (fun row => quadraticEntry row (fun j => (entry (cols[j]?.getD 0):ℝ)))) x +
      evaluate ((contract M ⟨n,shift cols⟩).map (fun i : Int => (i:ℝ))) x := by
  induction M generalizing x with
  | nil => simp [contract,evaluate]
  | cons h t ih =>
    cases x with
    | nil => simp [contract,evaluate]
    | cons a xs =>
      simp only [contract,List.map_cons,evaluate] at *
      rw [row_succ, ih]
      ring

/-- Every checked integer factor list contributes a nonnegative real linear
form whenever its input moment matrix is positive semidefinite. -/
theorem contracted_gram_nonnegative {M : MatrixForms} {x : List ℝ}
    (h : IsPositive M x) (f : Factors) :
    0 ≤ evaluate ((contract M f).map (fun i : Int => (i:ℝ))) x := by
  obtain ⟨n,cols⟩ := f
  induction n generalizing cols with
  | zero =>
    have zeroEval (L : MatrixForms) (y : List ℝ) :
        evaluate ((contract L ⟨0,cols⟩).map (fun i : Int => (i:ℝ))) y = 0 := by
      induction L generalizing y with
      | nil => rfl
      | cons head tl ih =>
        cases y with
        | nil => rfl
        | cons a ys =>
          have hz : head.foldl (fun (s : Int) (_ : ℕ × ℕ × Int) => s) 0 = 0 := by
            induction head <;> simp [*]
          simpa [contract,evaluate,dot,hz] using ih ys
    rw [zeroEval]
  | succ n ih =>
    rw [eval_succ]
    exact add_nonneg (h _) (ih _)

end Polya.GramReplay
