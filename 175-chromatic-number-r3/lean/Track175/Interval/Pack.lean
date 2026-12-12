module

public import Track175.Interval.Guard
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Track175.Interval.Exact
open Words Finset
set_option maxHeartbeats 600000

def pack (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * B^i

theorem pack_succ (n : ℕ) (f : ℕ → ℕ) : pack (n+1) f = pack n f + f n * B^n :=
  sum_range_succ _ _

theorem pack_mod (n y : ℕ) : pack n (digit y) = y % B^n := by
  induction n with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    rw [pack_succ,ih,Nat.mod_pow_succ,mul_comm (digit y n)]
    rfl

theorem pack_eq {n y : ℕ} (hy : y < B^n) : pack n (digit y) = y := by
  rw [pack_mod,Nat.mod_eq_of_lt hy]

theorem pack_bound {n a : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i ≤ a) :
    pack n f ≤ a*unitWord n := by
  induction n with
  | zero => simp [pack,unitWord]
  | succ n ih =>
    rw [pack_succ]
    have he : unitWord (n+1) = unitWord n + B^n := by
      rw [unit_succ,← unit_spec n]
      have ht : B-1+1 = B := by have := pos; omega
      nlinarith
    rw [he,mul_add]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (Nat.mul_le_mul_right _ (h n (by omega)))

theorem pack_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B) :
    pack n f < B^n := by
  have hh := pack_bound (a := B-1) (f := f) (n := n) (fun i hi => by have := h i hi; omega)
  have := unit_spec n
  omega

theorem digit_pack {n i : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < B) (hi : i < n) :
    digit (pack n f) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack_succ,mul_comm (f n)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · have he := digit_shift (pack_lt (n := i) (f := f) (fun _ hj => h _ (by omega))) (f i) 0
      simpa [digit,Nat.mod_eq_of_lt (h i hi)] using he
    · rw [digit_low hlt]
      exact ih (fun _ hj => h _ (by omega)) hlt

theorem pack_eq_of_digits {x n : ℕ} {f : ℕ → ℕ} (hx : x < B^n)
    (h : ∀ i < n, digit x i = f i) : pack n f = x := by
  refine Eq.trans ?_ (pack_eq hx)
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem pack_lower {a x i : ℕ} (h : ∀ j < i, digit x j ≤ a) :
    x % B^i * B ≤ 2*a*B^i := by
  have hh := pack_bound h
  rw [pack_mod] at hh
  have hu : unitWord i * B ≤ 2*B^i := by
    have ht : B-1+1 = B := by have := pos; omega
    have hk := unit_spec i
    have hl := Nat.mul_le_mul_right (unitWord i) (show 1 ≤ B-1 by have := two; omega)
    nlinarith
  exact (Nat.mul_le_mul_right B hh).trans (by rw [mul_assoc,mul_comm 2 a,mul_assoc]; gcongr)

def Box (i x v e : ℕ) := ∃ k r : ℕ, x = r + B^i * (v + B*k) ∧ r*B ≤ e*B^i

theorem Box.sum {i : ℕ} {s : Finset ℕ} {x v e : ℕ → ℕ}
    (h : ∀ j ∈ s, Box i (x j) (v j) (e j)) :
    Box i (∑ j ∈ s, x j) (∑ j ∈ s, v j) (∑ j ∈ s, e j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨k,r,hk,hr⟩ := h j (by simp)
    obtain ⟨l,t,hl,ht⟩ := ih (fun z hz => h _ (mem_insert_of_mem hz))
    refine ⟨k+l,r+t,?_⟩
    rw [sum_insert hj,sum_insert hj,sum_insert hj,hk,hl,add_mul,add_mul]
    exact ⟨by ring,Nat.add_le_add hr ht⟩

theorem Box.extract {i x v e : ℕ} (h : Box i x v e) (hv : v < B) (he : e < B) :
    digit x i = v := by
  obtain ⟨k,r,rfl,hr⟩ := h
  have ht := Nat.lt_of_mul_lt_mul_right
    (hr.trans_lt (by rw [mul_comm e]; exact Nat.mul_lt_mul_of_pos_left he (pow_pos pos i)))
  have hh := digit_shift ht (v+B*k) 0
  simpa [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv] using hh

theorem box_part {i x a : ℕ} (h : ∀ j < i, digit x j ≤ a) (j w : ℕ) (hj : j ≤ i) :
    Box i (x*(w*B^j)) (digit x (i-j)*w) (2*a*w) := by
  let d := i-j
  have hd : d+j = i := Nat.sub_add_cancel hj
  have he : x = x % B^d + B^d * (digit x d + B*(x/B^d/B)) := by
    rw [digit,Nat.mod_add_div,Nat.mod_add_div]
  refine ⟨(x/B^d/B)*w,x%B^d*(w*B^j),?_,?_⟩
  · rw [← show B^d * B^j = B^i by rw [← pow_add,hd]]
    change x * _ = _ + _ * (digit x d * w + _)
    linear_combination (w*B^j)*he
  · have hh := pack_lower (x := x) (a := a) (i := d) (fun z hz => h z (by omega))
    rw [← show B^d * B^j = B^i by rw [← pow_add,hd]]
    convert Nat.mul_le_mul_right (w*B^j) hh using 1 <;> ring

theorem convolution {n i x y a b : ℕ} (hn : n ≤ i+1) (hy : y < B^n)
    (ha : ∀ j ≤ i, digit x j ≤ a) (hb : ∀ j < n, digit y j ≤ b)
    (he : n*(2*a*b) < B) :
    digit (x*y) i = ∑ j ∈ range n, digit x (i-j) * digit y j := by
  have h := Box.sum (s := range n)
    (x := fun j => x*(digit y j * B^j))
    (v := fun j => digit x (i-j)*digit y j) (e := fun j => 2*a*digit y j)
    (fun j hj => box_part (i := i) (a := a) (fun z hz => ha z hz.le) j (digit y j)
      (by have := mem_range.mp hj; omega))
  rw [← mul_sum,show (∑ j ∈ range n,digit y j * B^j) = y from pack_eq hy] at h
  apply h.extract
  · refine lt_of_le_of_lt ?_ he
    rw [show n*(2*a*b) = ∑ _j ∈ range n, 2*a*b by simp]
    apply sum_le_sum
    intro j hj
    exact Nat.mul_le_mul ((ha _ (by omega)).trans (by omega)) (hb _ (mem_range.mp hj))
  · refine lt_of_le_of_lt ?_ he
    rw [show n*(2*a*b) = ∑ _j ∈ range n, 2*a*b by simp]
    exact sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hb _ (mem_range.mp hj))

end Track175.Interval.Exact
