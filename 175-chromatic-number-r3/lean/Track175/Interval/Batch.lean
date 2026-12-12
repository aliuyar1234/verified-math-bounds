module

public import Track175.Interval.Matrices

@[expose] public section

namespace Track175.Interval.Exact

def matchesAt : ℕ → List ℤ → List (ℕ × ℕ × ℕ) → Bool
  | _, [], [] => true
  | k, z::zs, (s,c,y)::ys =>
    pass matrices scalarCode k s c y z && matchesAt (k+1) zs ys
  | _, _, _ => false

def Batch (k : ℕ) (zs : List ℤ) := ∃ ys, matchesAt k zs ys = true

theorem Batch.append {k : ℕ} {a b : List ℤ} (ha : Batch k a) (hb : Batch (k+a.length) b) :
    Batch k (a ++ b) := by
  obtain ⟨xs, hx⟩ := ha
  obtain ⟨ys, hy⟩ := hb
  refine ⟨xs ++ ys, ?_⟩
  induction a generalizing k xs with
  | nil => cases xs <;> simp_all [matchesAt]
  | cons z zs ih =>
    cases xs with
    | nil => simp [matchesAt] at hx
    | cons x xs =>
      obtain ⟨s,c,y⟩ := x
      simp only [matchesAt,Bool.and_eq_true] at hx
      simp only [List.cons_append,matchesAt,hx.1,Bool.true_and]
      exact ih xs hx.2 (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hy)

end Track175.Interval.Exact
