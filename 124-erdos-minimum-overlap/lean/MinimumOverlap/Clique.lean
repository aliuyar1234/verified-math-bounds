import Mathlib.Tactic

namespace MinimumOverlap.Certificate

/-- Sum of products over unordered pairs of different positions. -/
def pairSum : List ℝ → ℝ
  | [] => 0
  | x :: xs => x * xs.sum + pairSum xs

private theorem real_sum (ys : List ℤ) : (ys.map (Int.cast : ℤ → ℝ)).sum = (ys.sum:ℝ) := by
  induction ys with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Int.cast_add,ih]

private theorem corner (xs : List ℝ) (hx : ∀ x ∈ xs, |x| ≤ 1) (t : ℝ) :
    ∃ ys : List ℤ, ys.length = xs.length ∧ (∀ y ∈ ys, y = 1 ∨ y = -1) ∧
      t * (ys.sum : ℝ) + pairSum (ys.map Int.cast) ≤ t * xs.sum + pairSum xs := by
  induction xs generalizing t with
  | nil => exact ⟨[],rfl,by simp,by simp [pairSum]⟩
  | cons x xs ih =>
    let s : ℤ := if 0 ≤ t + xs.sum then -1 else 1
    have hs : s = 1 ∨ s = -1 := by unfold s; split <;> simp
    have hmin : (s:ℝ) * (t + xs.sum) ≤ x * (t + xs.sum) := by
      obtain ⟨hl,hu⟩ := abs_le.mp (hx x List.mem_cons_self)
      unfold s; split
      next h => push_cast; exact mul_le_mul_of_nonneg_right hl h
      next h => push_cast; exact mul_le_mul_of_nonpos_right hu (le_of_not_ge h)
    obtain ⟨ys,hlen,hcube,hc⟩ := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (t+s)
    refine ⟨s :: ys,by simp [hlen],?_,?_⟩
    · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
      · exact hs
      · exact hcube z hz
    · simp only [List.sum_cons,Int.cast_add,List.map_cons,pairSum,real_sum] at hc ⊢
      linarith

private theorem parity (ys : List ℤ) (h : ∀ y ∈ ys, y = 1 ∨ y = -1) :
    ys.sum % 2 = (ys.length:ℤ) % 2 := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    specialize ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    simp only [List.sum_cons,List.length_cons,Nat.cast_succ]
    rcases hx with rfl | rfl <;> omega

private theorem corner_square (ys : List ℤ) (h : ∀ y ∈ ys, y = 1 ∨ y = -1) :
    (ys.sum:ℝ)^2 = ys.length + 2 * pairSum (ys.map Int.cast) := by
  induction ys with
  | nil => simp [pairSum]
  | cons x xs ih =>
    specialize ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    simp only [List.sum_cons,Int.cast_add,List.length_cons,Nat.cast_succ,List.map_cons,pairSum,real_sum] at ih ⊢
    rcases hx with rfl | rfl <;> norm_num only [Int.cast_one,Int.cast_neg] <;> nlinarith

/-- Every odd signed clique inequality holds on the cube, including fractional spins. -/
theorem odd_clique (xs : List ℝ) (h : ∀ x ∈ xs, |x| ≤ 1) (ho : Odd xs.length) :
    (1-(xs.length:ℝ))/2 ≤ pairSum xs := by
  obtain ⟨ys,hl,hcube,hmin⟩ := corner xs h 0
  obtain ⟨k,hk⟩ := ho
  have hp := parity ys hcube
  rw [hl,hk] at hp
  push_cast at hp
  have hs : 1 ≤ ys.sum ^ 2 := by
    have hn : ys.sum ≤ -1 ∨ 1 ≤ ys.sum := by omega
    rcases hn with hn | hn
    · nlinarith [mul_nonneg (show 0 ≤ -ys.sum-1 by omega) (show 0 ≤ -ys.sum+1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ ys.sum-1 by omega) (show 0 ≤ ys.sum+1 by omega)]
  have hs' : (1:ℝ) ≤ (ys.sum:ℝ)^2 := by exact_mod_cast hs
  have H := corner_square ys hcube
  rw [hl] at H
  linarith

end MinimumOverlap.Certificate
