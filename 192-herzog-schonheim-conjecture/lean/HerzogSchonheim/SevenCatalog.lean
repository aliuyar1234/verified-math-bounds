module

public import HerzogSchonheim.SevenSolvable

/-! # Certifying representatives of subgroups by prime extensions -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open Subgroup
open scoped Classical

abbrev Row := List ℕ
abbrev Rows := List Row

def turn (g x : ℕ) := times (times g x) (back g)
def power (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => times (power x k) x

theorem idx_turn (g x : Alt7) : idx (g*x*g⁻¹) = turn (idx g) (idx x) := by
  rw [idx_mul,idx_mul,idx_inv,turn]

theorem idx_pow (x : Alt7) (k : ℕ) : idx (x^k) = power (idx x) k := by
  induction k with
  | zero => rw [pow_zero,idx_one,power]
  | succ k ih => rw [pow_succ,idx_mul,ih,power]

def RowBound (H : Subgroup Alt7) (g : Alt7) (l : Row) : Prop :=
  ∀ x ∈ H, idx (g*x*g⁻¹) ∈ l

def Reps (n : ℕ) (L : Rows) : Prop :=
  ∀ H : Subgroup Alt7, Nat.card H = n → ∃ g : Alt7, ∃ l ∈ L, RowBound H g l

theorem RowBound.onto {H : Subgroup Alt7} {g : Alt7} {l : Row} (h : RowBound H g l)
    (hl : l.length ≤ Nat.card H) (i : ℕ) (hi : i ∈ l) : ∃ x ∈ H, idx (g*x*g⁻¹) = i := by
  let f (x : H) := idx (g*x.val*g⁻¹)
  have he : Set.range f = (l.toFinset : Set ℕ) := by
    refine Set.eq_of_subset_of_ncard_le (fun x ⟨y,hy⟩ => ?_) ?_
    · rw [← hy]
      exact List.mem_toFinset.mpr (h _ y.property)
    have hf : Function.Injective f := by
      intro a b hab
      exact Subtype.ext (mul_left_cancel (mul_right_cancel (idx_injective hab)))
    rw [Set.ncard_range_of_injective hf,Set.ncard_coe_finset]
    exact l.toFinset_card_le.trans hl
  obtain ⟨x,hx⟩ := (show i ∈ Set.range f by rw [he];exact List.mem_toFinset.mpr hi)
  exact ⟨_,x.property,hx⟩

def closedRow (l : Row) : Bool :=
  l.contains 0 && l.all fun i => l.contains (back i) && l.all fun j => l.contains (times i j)

def formed (n : ℕ) (L : Rows) := L.all fun l => Nat.beq l.length n && closedRow l

theorem formation {n : ℕ} {L : Rows} (h : formed n L) {l : Row} (hl : l ∈ L) :
    l.length = n ∧ 0 ∈ l ∧ ∀ i ∈ l, back i ∈ l ∧ ∀ j ∈ l, times i j ∈ l := by
  have hh := List.all_eq_true.mp h l hl
  simpa only [closedRow,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true,List.contains_iff_mem] using hh

def candidate (q : ℕ) (l : Row) (x : ℕ) : Bool :=
  !l.contains x && (l.all fun b => l.contains (turn x b)) && l.contains (power x q)

def witness (l : Row) (L : Rows) (i w : ℕ) : Bool :=
  let a := w % 4096
  Nat.blt a 2520 && L.any fun r => r.contains (turn a i) &&
    l.all fun b => r.contains (turn a b)

def certify (q : ℕ) (l : Row) (L : Rows) (w : ℕ) : Bool :=
  every 2520 fun i => !(candidate q l i) || witness l L i (Nat.shiftRight w (12*i))

theorem certify_sound {q : ℕ} {l : Row} {L : Rows} {w : ℕ} (h : certify q l L w)
    (i : ℕ) (hi : i < 2520) (hc : candidate q l i) :
    ∃ a : Alt7, ∃ r ∈ L, turn (idx a) i ∈ r ∧ ∀ b ∈ l, turn (idx a) b ∈ r := by
  have hh := (every_iff _ _).mp h i hi
  simp only [hc,Bool.not_true,Bool.false_or,witness,Bool.and_eq_true,Nat.blt_eq,List.any_eq_true,
    List.contains_iff_mem,List.all_eq_true] at hh
  obtain ⟨a,ha⟩ := exists_idx hh.1
  exact ⟨a,by rw [ha];exact hh.2⟩

end HerzogSchonheim.Exponents.Alt7
