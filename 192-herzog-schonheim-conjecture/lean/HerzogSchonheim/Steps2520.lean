module

public import HerzogSchonheim.Volumes2520

/-! # Certificates for removing one order at a time -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7

def CanDrop (l : List ℕ) (a c : ℕ) : Prop :=
  a ∈ l ∧ (c:ℚ) < target (l.erase a) + 1 ∧
  (target l ≤ c ∨ target l + (((l.erase a).map (Nat.gcd a)).sum : ℚ) ≤ c + (a:ℚ))

noncomputable instance (l : List ℕ) (a c : ℕ) : Decidable (CanDrop l a c) := by
  unfold CanDrop
  infer_instance

def Step (l : List ℕ) : Prop :=
  l = [] ∨ ∃ a c : ℕ, CanDrop l a c

def manual : List (List ℕ × ℕ) := [
  ([20, 21, 24, 36], 75),
  ([12, 18, 20], 40),
  ([12, 18, 20, 21], 55),
  ([10, 21, 24, 36], 69),
  ([10, 18, 21, 24], 57),
  ([10, 12, 18, 21], 45),
  ([9, 12, 20], 34),
  ([9, 12, 20, 21], 49),
  ([8, 12, 18], 28),
  ([8, 12, 18, 21], 43),
  ([8, 10, 12, 18], 34),
  ([8, 10, 12, 18, 21], 49),
  ([8, 9, 12], 22),
  ([8, 9, 12, 21], 37),
  ([8, 9, 10, 12], 28),
  ([8, 9, 10, 12, 21], 43),
  ([7, 20, 24, 36], 65),
  ([7, 12, 18, 20], 45),
  ([7, 10, 24, 36], 59),
  ([7, 10, 18, 24], 47),
  ([7, 10, 12, 18], 35),
  ([7, 9, 12, 20], 39),
  ([7, 8, 12, 18], 33),
  ([7, 8, 10, 36], 51),
  ([7, 8, 10, 18], 35),
  ([7, 8, 10, 12], 27),
  ([7, 8, 10, 12, 18], 39),
  ([7, 8, 9, 12], 27),
  ([7, 8, 9, 10, 12], 33),
  ([6, 9, 20], 30),
  ([6, 9, 10], 20),
  ([6, 8, 9], 18),
  ([6, 8, 9, 10], 24),
  ([6, 7, 9, 20], 35),
  ([6, 7, 9, 10], 25),
  ([6, 7, 8, 10], 23),
  ([6, 7, 8, 9], 23),
  ([6, 7, 8, 9, 10], 29),
  ([5, 8, 12, 18, 21], 45),
  ([5, 8, 9, 12, 21], 39),
  ([5, 7, 8, 12, 18], 35),
  ([5, 7, 8, 9, 12], 29),
  ([5, 6, 7, 8, 9], 25),
  ([4, 6, 9], 14),
  ([4, 6, 7, 9], 19),
  ([4, 5, 6, 7, 9], 21)]

def replay (l : List ℕ) (z : ℕ × ℕ) : Prop :=
  tested l ∧ (if z.1 = 0 then l = [] ∨ ((l,z.2) ∈ manual ∧ target l ≤ z.2) else CanDrop l z.1 z.2)

noncomputable instance (l : List ℕ) (z : ℕ × ℕ) : Decidable (replay l z) := by
  unfold replay
  infer_instance

def run : List (List ℕ) → List (ℕ × ℕ) → Prop
  | [], [] => True
  | l::ls, z::zs => replay l z ∧ run ls zs
  | _, _ => False

noncomputable instance runD (ls : List (List ℕ)) (zs : List (ℕ × ℕ)) : Decidable (run ls zs) :=
  match ls,zs with
  | [], [] => isTrue trivial
  | l::ls, z::zs =>
    let := runD ls zs
    inferInstanceAs (Decidable (replay l z ∧ run ls zs))
  | [], _::_ => isFalse id
  | _::_, [] => isFalse id

end HerzogSchonheim.Exponents.Alt7