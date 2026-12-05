import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace AmbidextrousSofa.IntegerDual

/-- Directions in a binary tree, with the low bit first. -/
inductive Key where
  | root
  | left (k : Key)
  | right (k : Key)
  deriving DecidableEq, Repr

/-- Missing subtrees are identically zero. -/
inductive Coeffs where
  | zero
  | node (a : Int) (l r : Coeffs)
  deriving Repr

def Coeffs.value (x : Key → ℝ) : Coeffs → ℝ
  | .zero => 0
  | .node a l r =>
    a * x .root + l.value (fun k => x (.left k)) + r.value (fun k => x (.right k))

def Coeffs.edit (k : Key) (a : Int) (p : Coeffs) : Coeffs :=
  match k, p with
  | .root, .zero => .node a .zero .zero
  | .root, .node b l r => .node (a + b) l r
  | .left i, .zero => .node 0 (edit i a .zero) .zero
  | .left i, .node b l r => .node b (edit i a l) r
  | .right i, .zero => .node 0 .zero (edit i a .zero)
  | .right i, .node b l r => .node b l (edit i a r)

theorem Coeffs.value_edit (k : Key) (a : Int) (p : Coeffs) (x : Key → ℝ) :
    (p.edit k a).value x = a * x k + p.value x := by
  induction k generalizing p x with
  | root => cases p <;> simp [edit, value, add_mul]; ring
  | left i ih => cases p <;> simp [edit, value, ih]; ring
  | right i ih => cases p <;> simp [edit, value, ih]; ring

abbrev Terms := List (Key × Int)

def eval (x : Key → ℝ) : Terms → ℝ
  | [] => 0
  | (k, a) :: ts => a * x k + eval x ts

def accumulate (w : Int) : Terms → Coeffs → Coeffs
  | [], p => p
  | (k, a) :: ts, p => accumulate w ts (p.edit k (w * a))

theorem value_accumulate (w : Int) (ts : Terms) (p : Coeffs) (x : Key → ℝ) :
    (accumulate w ts p).value x = w * eval x ts + p.value x := by
  induction ts generalizing p with
  | nil => simp [accumulate, eval]
  | cons t ts ih =>
    rcases t with ⟨k, a⟩
    simp [accumulate, eval, ih, Coeffs.value_edit]
    ring

structure Row where
  terms : Terms
  rhs : Int

abbrev Dual := List (Nat × Row)

def combine : Dual → Int → Coeffs → Int × Coeffs
  | [], v, p => (v, p)
  | (w, r) :: ds, v, p =>
    combine ds (v + w * r.rhs) (accumulate (-(w : Int)) r.terms p)

theorem combine_sound (ds : Dual) (x : Key → ℝ) (g v : Int) (p : Coeffs)
    (rows : ∀ t ∈ ds, eval x t.2.terms ≤ (g : ℝ) * t.2.rhs) :
    (g : ℝ) * v + p.value x ≤
      (g : ℝ) * (combine ds v p).1 + (combine ds v p).2.value x := by
  induction ds generalizing v p with
  | nil => rfl
  | cons t ds ih =>
    rcases t with ⟨w, r⟩
    have hr := rows (w, r) (by simp)
    have h := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
    have hi := ih (v + w * r.rhs) (accumulate (-(w : Int)) r.terms p)
      (fun t ht => rows t (List.mem_cons_of_mem _ ht))
    apply le_trans _ hi
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, value_accumulate, Int.cast_neg]
    dsimp at h
    linarith only [h]

inductive Box where
  | zero
  | node (lo hi : Int) (l r : Box)

def Box.bounds : Box → Key → Int × Int
  | .zero, _ => (0, 0)
  | .node a b _ _, .root => (a, b)
  | .node _ _ l _, .left k => l.bounds k
  | .node _ _ _ r, .right k => r.bounds k

def boxUpper : Coeffs → Box → Int
  | .zero, _ => 0
  | .node _ _ _, .zero => 0
  | .node a l r, .node u v bl br =>
    a * (if 0 ≤ a then v else u) + boxUpper l bl + boxUpper r br

theorem Coeffs.value_zero_at (p : Coeffs) (x : Key → ℝ) (h : ∀ k, x k = 0) :
    p.value x = 0 := by
  induction p generalizing x with
  | zero => rfl
  | node a l r hl hr => rw [value, hl _ (fun k => h (.left k)), hr _ (fun k => h (.right k)), h]; simp

def InBox (b : Box) (x : Key → ℝ) :=
  ∀ k, ((b.bounds k).1 : ℝ) ≤ x k ∧ x k ≤ ((b.bounds k).2 : ℝ)

theorem boxUpper_sound (p : Coeffs) (b : Box) (x : Key → ℝ) (hb : InBox b x) :
    p.value x ≤ (boxUpper p b : ℝ) := by
  induction p generalizing b x with
  | zero => simp [Coeffs.value, boxUpper]
  | node a l r hl hr =>
    cases b with
    | zero =>
      have h : ∀ k, x k = 0 := fun k => by
        have := hb k
        simpa [Box.bounds, le_antisymm_iff] using this.2.antisymm this.1
      rw [Coeffs.value_zero_at _ _ h]
      simp [boxUpper]
    | node lo hi bl br =>
      have hl' := hl bl (fun k => x (.left k)) (fun k => hb (.left k))
      have hr' := hr br (fun k => x (.right k)) (fun k => hb (.right k))
      have h := hb .root
      change (lo : ℝ) ≤ x .root ∧ x .root ≤ (hi : ℝ) at h
      simp only [boxUpper, Coeffs.value, Int.cast_add, Int.cast_mul]
      apply add_le_add (add_le_add _ hl') hr'
      split
      · exact mul_le_mul_of_nonneg_left h.2 (by exact_mod_cast ‹(0 : Int) ≤ a›)
      · exact mul_le_mul_of_nonpos_left h.1 (by exact_mod_cast le_of_not_ge ‹¬(0 : Int) ≤ a›)

def upper (ds : Dual) (b : Box) (g v : Int) (objective : Terms) : Int :=
  let (s, p) := combine ds v (accumulate 1 objective .zero)
  g * s + boxUpper p b

theorem upper_sound (ds : Dual) (b : Box) (x : Key → ℝ) (g v : Int) (objective : Terms)
    (hb : InBox b x) (rows : ∀ t ∈ ds, eval x t.2.terms ≤ (g : ℝ) * t.2.rhs) :
    (g : ℝ) * v + eval x objective ≤ (upper ds b g v objective : ℝ) := by
  let p := accumulate 1 objective .zero
  have hc := combine_sound ds x g v p rows
  have hu := boxUpper_sound (combine ds v p).2 b x hb
  simp only [p, value_accumulate, Coeffs.value, Int.cast_one, one_mul, add_zero] at hc
  change _ ≤ ((g * (combine ds v p).1 + boxUpper (combine ds v p).2 b : Int) : ℝ)
  push_cast
  exact hc.trans (add_le_add le_rfl hu)

theorem infeasible_of_negative (ds : Dual) (b : Box) (g : Int)
    (negative : upper ds b g 0 [] < 0) :
    ¬ ∃ x, InBox b x ∧ ∀ t ∈ ds, eval x t.2.terms ≤ (g : ℝ) * t.2.rhs := by
  rintro ⟨x, hb, hr⟩
  have h := upper_sound ds b x g 0 [] hb hr
  simp only [Int.cast_zero, mul_zero, eval, add_zero] at h
  exact (not_lt_of_ge h) (by exact_mod_cast negative)

end AmbidextrousSofa.IntegerDual
