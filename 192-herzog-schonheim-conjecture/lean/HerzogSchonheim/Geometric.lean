module

public import HerzogSchonheim.Theta
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exact finite expectations for the exponent comparisons -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Theta
open scoped Classical

structure Axis where
  r : ℚ
  pos : 0 < r
  lt : r < 1
  cap : ℕ
  level : ℕ → ℕ
  add : ∀ a b, 0 < a → 0 < b → level (a*b) = level a + level b

abbrev Point := List ℕ
abbrev Box := List Axis

def avg : Box → (Point → ℚ) → ℚ
  | [], f => f []
  | a::c, f => geometric a.r a.cap fun j => avg c fun x => f (j::x)

def code (c : Box) (d : ℕ) := c.map (fun a => a.level d)
def highPoint (c : Box) := c.map Axis.cap
def wt (c : Box) (d : ℕ) := (c.map fun a => a.r ^ a.level d).prod
def base (c : Box) := (c.map fun a => 1 - a.r).prod

def Fits (c : Box) (d : ℕ) : Prop := ∀ a ∈ c, a.level d < a.cap

def Pass : Box → ℕ → Point → Prop
  | [], _, _ => True
  | _::_, _, [] => False
  | a::c, d, j::x => a.level d ≤ j ∧ Pass c d x

variable {r : ℚ} {k : ℕ} {c : Box}

theorem geo_mono (hr : 0 < r) (hr' : r < 1) {f g : ℕ → ℚ} (h : ∀ j, f j ≤ g j) :
    geometric r k f ≤ geometric r k g := by
  induction k generalizing f g with
  | zero => exact h _
  | succ k ih =>
    rw [geometric,geometric]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hr'.le))
      (mul_le_mul_of_nonneg_left (ih fun _ => h _) hr.le)

theorem geo_const (r : ℚ) (k : ℕ) (u : ℚ) : geometric r k (fun _ => u) = u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [geometric,ih];ring

theorem geo_add (f g : ℕ → ℚ) : geometric r k (fun j => f j + g j) =
    geometric r k f + geometric r k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [geometric,ih (fun j => f (j+1)) (fun j => g (j+1))]
    ring

theorem geo_scale (u : ℚ) (f : ℕ → ℚ) :
    geometric r k (fun j => u * f j) = u * geometric r k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [geometric,ih (fun j => f (j+1))]
    ring

theorem avg_mono {f g : Point → ℚ} (h : ∀ x, f x ≤ g x) : avg c f ≤ avg c g := by
  induction c generalizing f g with
  | nil => exact h _
  | cons a c ih => exact geo_mono a.pos a.lt (fun j => ih fun x => h (j::x))

theorem avg_const (c : Box) (u : ℚ) : avg c (fun _ => u) = u := by
  induction c with
  | nil => rfl
  | cons a c ih => rw [avg,ih,geo_const]

theorem avg_add (c : Box) (f g : Point → ℚ) :
    avg c (fun x => f x + g x) = avg c f + avg c g := by
  induction c generalizing f g with
  | nil => rfl
  | cons a c ih =>
    simp only [avg,ih,geo_add]

theorem avg_scale (c : Box) (u : ℚ) (f : Point → ℚ) :
    avg c (fun x => u * f x) = u * avg c f := by
  induction c generalizing f with
  | nil => rfl
  | cons a c ih => simp only [avg,ih,geo_scale]

theorem avg_sum {ι : Type*} (c : Box) (T : Finset ι) (f : ι → Point → ℚ) :
    avg c (fun x => ∑ i ∈ T, f i x) = ∑ i ∈ T, avg c (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert a T ha ih => simp_rw [sum_insert ha];rw [avg_add,ih]

theorem avg_geo (c : Box) (r : ℚ) (k : ℕ) (f : Point → ℕ → ℚ) :
    avg c (fun x => geometric r k (f x)) =
      geometric r k (fun j => avg c fun x => f x j) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [geometric,avg_add,avg_scale,ih (fun x j => f x (j+1))]

theorem avg_comm (c d : Box) (f : Point → Point → ℚ) :
    avg c (fun x => avg d (f x)) = avg d (fun y => avg c fun x => f x y) := by
  induction d generalizing f with
  | nil => rfl
  | cons a d ih =>
    simp only [avg]
    rw [avg_geo c a.r a.cap (fun x j => avg d fun y => f x (j::y))]
    simp_rw [ih (fun x y => f x (_::y))]

end HerzogSchonheim.Exponents
