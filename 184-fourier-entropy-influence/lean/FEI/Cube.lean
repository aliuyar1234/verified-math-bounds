module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
A cube is a parenthesized product of two-point spaces. The very same product
indexes masks, with false meaning absent. The Walsh characters are products
of the selected signs and the transform is an explicit uniform average.
-/
noncomputable section
namespace FEI
open Finset
open scoped Classical

inductive Cube
  | unit
  | bit
  | pair (left right : Cube)

infixr:75 " ⊗ᶜ " => Cube.pair

namespace Cube

@[reducible] def X : Cube → Type
  | unit => Unit
  | bit => Bool
  | pair l r => X l × X r

instance instFin : (a : Cube) → Fintype a.X
  | unit => inferInstanceAs (Fintype Unit)
  | bit => inferInstanceAs (Fintype Bool)
  | pair a b => @instFintypeProd _ _ (instFin a) (instFin b)

def n : Cube → ℕ
  | unit => 0
  | bit => 1
  | pair a b => n a + n b

def nil : (a : Cube) → a.X
  | unit => ()
  | bit => false
  | pair a b => (a.nil, b.nil)

instance (a : Cube) : Nonempty a.X := ⟨a.nil⟩

def size : (a : Cube) → a.X → ℝ
  | unit, _ => 0
  | bit, s => if (s : Bool) = true then 1 else 0
  | pair a b, (s,t) => a.size s + b.size t

def sub : (a : Cube) → a.X → a.X → Prop
  | unit, _, _ => True
  | bit, s, t => (s : Bool) = true → (t : Bool) = true
  | pair a b, (s,t), (u,v) => a.sub s u ∧ b.sub t v

def χ : (a : Cube) → a.X → a.X → ℝ
  | unit, _, _ => 1
  | bit, s, x => if (s : Bool) = true then (if (x : Bool) = true then 1 else -1) else 1
  | pair a b, (s,t), (x,y) => a.χ s x * b.χ t y

end Cube

open Cube
variable {a b : Cube}

abbrev Fn (a : Cube) := a.X → ℝ

def avg {c : Cube} (f : Fn c) := (∑ x, f x) / Fintype.card c.X
def hat (f : Fn a) (s : a.X) := avg (c := a) fun x => f x * a.χ s x
def power (f : Fn a) : Fn a := fun s => hat f s ^ 2
def Boolean (f : Fn a) := ∀ x, f x = 0 ∨ f x = 1

def tensor (f : Fn a) (g : Fn b) : Fn (a ⊗ᶜ b) := fun (x,y) => f x * g y
infixr:72 " ⊗ₓ " => tensor
def neg (f : Fn a) : Fn a := fun x => 1 - f x
def join (f : Fn a) (g : Fn b) := neg (neg f ⊗ₓ neg g)
def lit : Fn bit := fun x => if (x : Bool) = true then 1 else 0

/-- All input occurrences under a binary gate belong to disjoint factors. -/
inductive Tree : ∀ {a : Cube}, Fn a → Prop
  | leaf : Tree lit
  | const (a : Cube) (v : ℝ) (hv : v = 0 ∨ v = 1) : Tree (a := a) (fun _ => v)
  | and {a b : Cube} {f : Fn a} {g : Fn b} : Tree f → Tree g → Tree (f ⊗ₓ g)
  | or {a b : Cube} {f : Fn a} {g : Fn b} : Tree f → Tree g → Tree (join f g)

/-- A subclass of monotone read-two formulas. Each input occurs at most
once in each of the two branches. -/
def TwoBranches (f : Fn a) : Prop :=
  ∃ g h : Fn a, Tree g ∧ Tree h ∧ ∀ x, f x = 1 - (1 - g x) * (1 - h x)

/-- A sum of strictly positive weights on the true bits. -/
inductive Score : ∀ {a : Cube}, Fn a → Prop
  | nil : Score (a := unit) (fun _ => 0)
  | single (w : ℝ) (hw : 0 < w) : Score (a := bit) (fun x => w * lit x)
  | pair {a b : Cube} {f : Fn a} {g : Fn b} :
      Score f → Score g → Score (a := a ⊗ᶜ b) (fun (x,y) => f x + g y)

def PositiveThreshold (f : Fn a) : Prop :=
  ∃ (w : Fn a) (t : ℝ), Score w ∧ ∀ x, f x = if t ≤ w x then 1 else 0

/-- Spectral mass of supersets, and the unnormalized first moment of added bits. -/
def upper (p : Fn a) (s : a.X) := ∑ t, if a.sub s t then p t else 0
def extra (p : Fn a) (s : a.X) :=
  ∑ t, if a.sub s t then (a.size t - a.size s) * p t else 0
def deg (p : Fn a) := ∑ t, a.size t * p t
def endpoint (p : Fn a) := ∑ s, p s * (extra p s / upper p s)

/-- Public statistics use the sign output, with the empty mask included. -/
def sign (f : Fn a) : Fn a := fun x => 2 * f x - 1
def I (f : Fn a) := deg (power (sign f))
def M (f : Fn a) := endpoint (power (sign f))

theorem sum_pair (F : Fn (a ⊗ᶜ b)) :
    ∑ x, F x = ∑ x : a.X, ∑ y : b.X, F (x,y) :=
  Fintype.sum_prod_type (fun z : a.X × b.X => F z)

theorem sum_bit (f : Fn bit) : ∑ x, f x = f false + f true := by
  change (∑ x : Bool, f x) = _
  rw [Fintype.sum_bool, add_comm]

theorem sum_unit (f : Fn unit) : ∑ x, f x = f () := by
  change (∑ x : Unit, f x) = _
  simp

theorem avg_pair (F : Fn (a ⊗ᶜ b)) :
    avg F = avg (c := a) (fun x => avg (c := b) fun y => F (x,y)) := by
  unfold avg
  rw [sum_pair]
  change _ / (Fintype.card (a.X × b.X) : ℝ) = _
  simp only [Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, ← sum_mul]
  ring

theorem avg_bit (f : Fn bit) : avg f = (f false + f true) / 2 := by
  unfold avg
  rw [sum_bit]
  change _ / (Fintype.card Bool : ℝ) = _
  norm_num

theorem avg_unit (f : Fn unit) : avg f = f () := by
  unfold avg
  rw [sum_unit]
  change _ / (Fintype.card Unit : ℝ) = _
  simp

theorem avg_const (a : Cube) (v : ℝ) : avg (c := a) (fun _ => v) = v := by
  have hn : (Fintype.card a.X : ℝ) ≠ 0 := by positivity
  simp [avg, mul_div_cancel_left₀ _ hn]

theorem avg_mul (u : ℝ) (f : Fn a) : avg (c := a) (fun x => u * f x) = u * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_add (f g : Fn a) :
    avg (c := a) (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_sub (f g : Fn a) :
    avg (c := a) (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_neg (f : Fn a) : avg (neg f) = 1 - avg f := by
  unfold neg
  rw [avg_sub, avg_const]

theorem avg_tensor (f : Fn a) (g : Fn b) : avg (f ⊗ₓ g) = avg f * avg g := by
  rw [avg_pair]
  simp only [tensor, avg_mul]
  simp only [avg, ← sum_mul]
  ring

theorem hat_tensor (f : Fn a) (g : Fn b) (s : a.X) (t : b.X) :
    hat (f ⊗ₓ g) (s,t) = hat f s * hat g t := by
  unfold hat
  rw [← avg_tensor]
  congr 1
  funext ⟨x,y⟩
  simp only [tensor, χ]
  ring

theorem power_tensor (f : Fn a) (g : Fn b) :
    power (f ⊗ₓ g) = power f ⊗ₓ power g := by
  funext ⟨s,t⟩
  simp only [power, hat_tensor, tensor, mul_pow]

@[simp] theorem χ_nil (a : Cube) (x : a.X) : a.χ a.nil x = 1 := by
  induction a with
  | unit => rfl
  | bit => rfl
  | pair a b ha hb => obtain ⟨x,y⟩ := x; simp [χ, nil, ha, hb]

@[simp] theorem size_nil (a : Cube) : a.size a.nil = 0 := by
  induction a <;> simp_all [size, nil]

theorem sub_nil (a : Cube) (x : a.X) : a.sub a.nil x := by
  induction a with
  | unit => trivial
  | bit => simp [sub, nil]
  | pair a b ha hb => obtain ⟨x,y⟩ := x; exact ⟨ha x, hb y⟩

theorem sub_self (a : Cube) (x : a.X) : a.sub x x := by
  induction a with
  | unit => trivial
  | bit => exact id
  | pair a b ha hb => obtain ⟨x,y⟩ := x; exact ⟨ha x, hb y⟩

theorem sub_size (a : Cube) (s t : a.X) (h : a.sub s t) : a.size s ≤ a.size t := by
  induction a with
  | unit => exact le_rfl
  | bit => cases s <;> cases t <;> simp_all [sub,size]
  | pair a b ha hb =>
    obtain ⟨s,r⟩ := s
    obtain ⟨u,v⟩ := t
    exact add_le_add (ha s u h.1) (hb r v h.2)

theorem size_nn (a : Cube) (s : a.X) : 0 ≤ a.size s := by
  simpa using sub_size a a.nil s (sub_nil a s)

theorem sub_ne_nil {s t : a.X} (h : a.sub s t) (hs : s ≠ a.nil) : t ≠ a.nil := by
  rintro rfl
  apply hs
  clear hs
  induction a with
  | unit => cases s; rfl
  | bit => cases s <;> simp_all [sub,nil]
  | pair a b ha hb =>
    obtain ⟨s,t⟩ := s
    exact Prod.ext (ha h.1) (hb h.2)

@[simp] theorem hat_nil (f : Fn a) : hat f a.nil = avg f := by simp [hat]

theorem avg_χ (a : Cube) (s : a.X) :
    avg (c := a) (a.χ s) = if s = a.nil then 1 else 0 := by
  induction a with
  | unit => cases s; rw [avg_unit]; simp [χ,nil]
  | bit => cases s <;> rw [avg_bit] <;> norm_num [χ,nil]
  | pair a b ha hb =>
    obtain ⟨s,t⟩ := s
    change avg (a.χ s ⊗ₓ b.χ t) = _
    rw [avg_tensor, ha, hb]
    by_cases h : s = a.nil <;> by_cases k : t = b.nil <;> simp [h,k,nil]

theorem hat_affine (f : Fn a) (r v : ℝ) {s : a.X} (hs : s ≠ a.nil) :
    hat (a := a) (fun x => r * f x + v) s = r * hat f s := by
  simp only [hat, add_mul, mul_assoc]
  rw [avg_add, avg_mul, avg_mul, avg_χ, ite_eq_right hs, mul_zero, add_zero]

theorem Boolean.neg {f : Fn a} (hf : Boolean f) : Boolean (FEI.neg f) := by
  intro x
  rcases hf x with h|h <;> simp [FEI.neg,h]

theorem Boolean.tensor {f : Fn a} {g : Fn b} (hf : Boolean f) (hg : Boolean g) :
    Boolean (f ⊗ₓ g) := by
  rintro ⟨x,y⟩
  rcases hf x with h|h <;> simp [FEI.tensor,h,hg y]

theorem Tree.boolean {f : Fn a} (hf : Tree f) : Boolean f := by
  induction hf with
  | leaf => intro x; unfold lit; split <;> simp
  | const _ _ hv => exact fun _ => hv
  | and _ _ ih ig => exact ih.tensor ig
  | or _ _ ih ig => exact (ih.neg.tensor ig.neg).neg

theorem Boolean.bounds {f : Fn a} (hf : Boolean f) : 0 ≤ avg f ∧ avg f ≤ 1 := by
  have h (g : Fn a) (hg : Boolean g) : 0 ≤ avg g :=
    div_nonneg (sum_nonneg fun x _ => by rcases hg x with h|h <;> simp [h]) (by positivity)
  have := h _ hf.neg
  rw [avg_neg] at this
  exact ⟨h f hf, sub_nonneg.mp this⟩

end FEI
