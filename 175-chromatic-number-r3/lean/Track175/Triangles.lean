module

public import Track175.Residual.Entries

@[expose] public section

/-! Triangle rows are keyed by all three ordered side lengths. A binary
partition is used only to accelerate grouping. At a leaf the keys themselves
must agree, so the correctness proof does not depend on collision freedom. -/
namespace Track175.Triangle
open Words
set_option maxHeartbeats 1000000

abbrev Key := ℕ × ℕ × ℕ
abbrev Item := Key × ℤ

def key (a b c : ℕ) : Key :=
  let u := min a b
  let v := max a b
  (min u c, max u (min v c), max v c)

def item (a b c : ℕ) (w : ℤ) : Item := (key a b c, w)

def bit (n : ℕ) (q : Item) :=
  let (a,b,c) := q.1
  let m := 1000000007
  (((a*m+b)*m+c)/2^n)%2 == 1

def homogeneous (k : Key) : List Item → Bool
  | [] => true
  | q :: qs => q.1 == k && homogeneous k qs

def balance : List Item → ℤ
  | [] => 0
  | q :: qs => q.2 + balance qs

def leaf : List Item → Bool
  | [] => true
  | q :: qs => homogeneous q.1 qs && decide (q.2 + balance qs ≤ 0)

def settle : ℕ → List Item → Bool
  | 0, qs => leaf qs
  | n+1, qs => leaf qs ||
      (settle n (qs.filter (bit n)) && settle n (qs.filter (fun q => !(bit n q))))

noncomputable section

def value (T : Key → ℝ) : List Item → ℝ
  | [] => 0
  | q :: qs => (q.2:ℝ)*T q.1 + value T qs

theorem value_append (T : Key → ℝ) (a b : List Item) :
    value T (a ++ b) = value T a + value T b := by
  induction a with
  | nil => simp [value]
  | cons q qs ih => simp only [List.cons_append, value, ih, add_assoc]

theorem value_split (T : Key → ℝ) (p : Item → Bool) (qs : List Item) :
    value T qs = value T (qs.filter p) + value T (qs.filter (fun q => !(p q))) := by
  induction qs with
  | nil => simp [value]
  | cons q qs ih =>
    cases h : p q <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,value,ih] <;> ring

theorem homogeneous_value (T : Key → ℝ) (k : Key) {qs : List Item} (h : homogeneous k qs) :
    value T qs = balance qs * T k := by
  induction qs with
  | nil => simp [balance,value]
  | cons q qs ih =>
    simp only [homogeneous, Bool.and_eq_true, beq_iff_eq] at h
    rw [value, ih h.2, h.1, balance, Int.cast_add, add_mul]

theorem leaf_sound {T : Key → ℝ} (ht : ∀ k, 0 ≤ T k) {qs : List Item} (h : leaf qs) :
    value T qs ≤ 0 := by
  cases qs with
  | nil => exact le_rfl
  | cons q qs =>
    simp only [leaf, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [value, homogeneous_value T q.1 h.1, ← add_mul, ← Int.cast_add]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h.2) (ht _)

theorem settle_sound {T : Key → ℝ} (ht : ∀ k, 0 ≤ T k) {qs : List Item} {n : ℕ}
    (h : settle n qs) : value T qs ≤ 0 := by
  induction n generalizing qs with
  | zero => exact leaf_sound ht h
  | succ n ih =>
    rw [settle, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with he|⟨ha,hb⟩
    · exact leaf_sound ht he
    rw [value_split T (bit n)]
    exact add_nonpos (ih ha) (ih hb)

end

structure Upper where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  w : ℕ

structure Cut where
  outside : Bool
  a : ℕ
  b : ℕ
  c : ℕ
  v : ℕ
  w : ℕ
  z : ℕ
  mass : ℕ

def upperItem (u : Upper) : Item := item u.a u.b u.c (-(u.w:ℤ))

def cutItems (q : Cut) : List Item :=
  let m : ℤ := if q.outside then -(q.mass:ℤ) else q.mass
  [item q.a q.b q.v (-m), item q.a q.c q.w (-m), item q.b q.c q.z m]

def linked (e : Entry) : List Item := e.qs.map fun q => item e.r e.s q.d q.w

def upperOK (u : Upper) : Bool := decide (u.d = u.a ∨ u.d = u.b ∨ u.d = u.c)

def gram (q : Cut) : Bool :=
  let a := 2*(q.a:ℤ)^2
  let b := 2*(q.b:ℤ)^2
  let c := 2*(q.c:ℤ)^2
  let x := (q.a:ℤ)^2 + (q.b:ℤ)^2 - (q.v:ℤ)^2
  let y := (q.a:ℤ)^2 + (q.c:ℤ)^2 - (q.w:ℤ)^2
  let z := (q.b:ℤ)^2 + (q.c:ℤ)^2 - (q.z:ℤ)^2
  decide (0 < a ∧ x^2 ≤ a*b ∧ y^2 ≤ a*c ∧
    (a*z-x*y)^2 ≤ (a*b-x^2)*(a*c-y^2))

noncomputable section

def routed (T : Key → ℝ) (a b c : ℕ) := T (key a b c)

def upperScalar (F : ℕ → ℝ) (u : Upper) := (u.w:ℝ)*F u.d

def cutScalar (F : ℕ → ℝ) (q : Cut) :=
  (q.mass:ℝ) * if q.outside then 1 - F q.v - F q.w + F q.z - F q.a else F q.a

def cutExpr (F : ℕ → ℝ) (T : Key → ℝ) (q : Cut) :=
  F q.a - routed T q.a q.b q.v - routed T q.a q.c q.w + routed T q.b q.c q.z

def Cut.Holds (F : ℕ → ℝ) (T : Key → ℝ) (q : Cut) :=
  if q.outside then cutExpr F T q ≤ 1 - F q.v - F q.w + F q.z
  else 0 ≤ cutExpr F T q

theorem cut_positive {F : ℕ → ℝ} {T : Key → ℝ} {q : Cut} (h : Cut.Holds F T q) :
    0 ≤ cutScalar F q + value T (cutItems q) := by
  cases ho : q.outside <;>
    simp [Cut.Holds, cutExpr, routed, cutScalar, cutItems, item, value, ho] at h ⊢
  · linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) q.mass) h]
  · linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) q.mass)]

theorem cuts_positive {F : ℕ → ℝ} {T : Key → ℝ} {cs : List Cut}
    (h : ∀ c ∈ cs, Cut.Holds F T c) :
    0 ≤ (cs.map (cutScalar F)).sum + value T (cs.flatMap cutItems) := by
  induction cs with
  | nil => simp [value]
  | cons c cs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, value_append]
    linarith only [cut_positive h.1,ih h.2]

theorem uppers_positive {F : ℕ → ℝ} {T : Key → ℝ} {us : List Upper}
    (h : ∀ u ∈ us, routed T u.a u.b u.c ≤ F u.d) :
    0 ≤ (us.map (upperScalar F)).sum + value T (us.map upperItem) := by
  induction us with
  | nil => simp [value]
  | cons u us ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, List.sum_cons, List.map_cons, value, upperScalar, upperItem, item]
    simp only [Int.cast_neg,Int.cast_natCast]
    have hu := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α := ℝ) u.w)
    unfold routed at hu
    linarith only [hu,ih h.2]

end
end Track175.Triangle
