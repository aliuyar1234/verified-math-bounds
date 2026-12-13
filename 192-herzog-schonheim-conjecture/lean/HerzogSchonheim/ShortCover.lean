module

public import HerzogSchonheim.TailTree
public import HerzogSchonheim.DensityShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The uniform cost of all admissible indices above seven -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {n p : ℕ}

structure Last (n p : ℕ) : Prop where
  pos : 0 < n
  pad : 210^8 ∣ n
  prime : p.Prime
  large : 7 < p
  small : p < 29
  primes : n.primeFactors = {2,3,5,7,p}

namespace Last
variable (h : Last n p)
include h

theorem mem : p ∈ [11,13,17,19,23] :=
  (by decide +kernel : ∀ q ∈ List.range 29, Nat.Prime q → 7 < q → q ∈ [11,13,17,19,23])
    _ (List.mem_range.mpr h.small) h.prime h.large

theorem th : Scheme (theta n) n :=
  (theta_scheme h.pos ((by decide : 10 ∣ 210^8).trans h.pad)).1

theorem ps : Scheme (psi n) n :=
  (psi_scheme h.pos ((by decide : 70 ∣ 210^8).trans h.pad)).1

theorem pd : p ∣ n := Nat.dvd_of_mem_primeFactors (by rw [h.primes];simp)

theorem low_rate : 16/77 ≤ rate n := by
  rw [rate,h.primes]
  have := h.mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at this
  rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem rate_pos : 0 < rate n := lt_of_lt_of_le (by norm_num) h.low_rate

theorem smooth {d : ℕ} (hd : d ∣ n) (q : ℕ) (hq : q.Prime) (hq' : q ∣ d) :
    q ∈ [p,2,3,5,7] := by
  have he := hq.mem_primeFactors (hq'.trans hd) h.pos.ne'
  rw [h.primes] at he
  simp at he ⊢
  tauto

omit h in
def above (p : ℕ) : List ℕ := [p,8,9,10,12,14,15,21,49]

set_option maxHeartbeats 6000000 in
theorem cost_above : density (theta n) (above p).toFinset id ≤ 21/10 * rate n := by
  have hc : ∀ q ∈ [11,13,17,19,23], checkList (above q) 1 = true ∧
      valueList (above q) 1 ≤ 21/10 * (16/77) := by decide +kernel
  have hh (a : ℕ) (ha : a ∈ above p) : a ∣ n := by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.pd
    exact (by decide +kernel : ∀ x ∈ [8,9,10,12,14,15,21,49], x ∣ 210^8) a ha |>.trans h.pad
  rw [theta_table h.th _ hh (hc p h.mem).1]
  exact (hc p h.mem).2.trans (mul_le_mul_of_nonneg_left h.low_rate (by norm_num))

theorem implies_above {d : ℕ} (hd : d ∣ n) (hl : 8 ≤ d) :
    ∃ a ∈ above p, Implies (theta n) d a := by
  have test : ∀ q ∈ [11,13,17,19,23], branch (above q) [] [q,2,3,5,7] 8 5 1 = true := by
    decide +kernel
  exact branch_sound (by decide : 0 < 1) (test p h.mem) (h.smooth hd) hl (by simp)
    (by omega) (one_dvd _)

theorem binary_cost : density (theta n) ([8,14] : List ℕ).toFinset id = 5/28 := by
  have hh (a : ℕ) (ha : a ∈ [8,14]) : a ∣ n :=
    ((by decide +kernel : ∀ a ∈ [8,14], a ∣ 210^8) a ha).trans h.pad
  rw [theta_table h.th _ hh (by decide +kernel)]
  decide +kernel

end Last
end HerzogSchonheim.Exponents

