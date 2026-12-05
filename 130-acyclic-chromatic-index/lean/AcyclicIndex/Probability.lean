import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace AcyclicIndex

/-- Finite trees of uniform draws. An outcome identifies a complete trajectory by
the child indices along its path, even if its leaf label is shared by other paths. -/
inductive Tree (α : Type)
  | leaf (a : α)
  | draw (n : Nat) (child : Fin (n+1) → Tree α)

namespace Tree

def bind (t : Tree α) (k : α → Tree β) : Tree β :=
  match t with
  | .leaf a => k a
  | .draw n child => .draw n (fun i => (child i).bind k)

/-- Sum of terminal rewards, with each path weighted by the product of its
reciprocal branching degrees. -/
def mean (t : Tree α) (r : α → ℚ) : ℚ :=
  match t with
  | .leaf a => r a
  | .draw n child => (∑ i, (child i).mean r) / ((n:ℚ)+1)

theorem mean_const (t : Tree α) (c : ℚ) : t.mean (fun _ => c) = c := by
  induction t with
  | leaf => rfl
  | draw n child ih =>
    simp [mean, ih, add_mul, Nat.cast_add_one]
    field_simp

theorem mean_bind (t : Tree α) (k : α → Tree β) (r : β → ℚ) :
    (t.bind k).mean r = t.mean (fun a => (k a).mean r) := by
  induction t with
  | leaf => rfl
  | draw n child ih => simp only [bind, mean, ih]

theorem mean_nonneg (t : Tree α) {r : α → ℚ} (h : ∀ a, 0 ≤ r a) :
    0 ≤ t.mean r := by
  induction t with
  | leaf a => exact h a
  | draw n child ih => exact div_nonneg (Finset.sum_nonneg fun i _ => ih i) (by positivity)

def uniform (xs : List α) (onEmpty : Tree β) (k : α → Tree β) : Tree β :=
  match xs with
  | [] => onEmpty
  | a :: as => .draw as.length (fun i => k ((a::as)[i.val]'(by simp)))

theorem uniform_lower {r : β → ℚ} (hr : ∀ x, 0 ≤ r x) (xs : List α)
    (fail : Tree β) (k : α → Tree β) (x : α) (hx : x ∈ xs) :
    (k x).mean r / xs.length ≤ (uniform xs fail k).mean r := by
  cases xs with
  | nil => simp at hx
  | cons a as =>
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
    let j : Fin (as.length + 1) := ⟨i, by simpa using hi⟩
    simp only [uniform, mean, List.length_cons, Nat.cast_add_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := Finset.single_le_sum (f := fun z : Fin (as.length+1) =>
      (k ((a::as)[z.val]'(by simp))).mean r)
      (fun z _ => mean_nonneg _ hr) (Finset.mem_univ j)
    simpa [j, hxi] using h

/-- Chronological labels of every draw, with the exact weight of each trajectory. -/
def weightedLeaves (t : Tree α) : List (List Nat × α × ℚ) :=
  match t with
  | .leaf a => [([], a, 1)]
  | .draw n child => (List.finRange (n+1)).flatMap fun i =>
      (child i).weightedLeaves.map fun (p,a,w) => (i.val::p,a,w/((n:ℚ)+1))

end Tree
end AcyclicIndex
