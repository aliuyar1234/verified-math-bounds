module

public import FEI.Spectrum

@[expose] public section


/-! Disjoint AND/OR trees of depth h with 2^h leaves. -/
noncomputable section
namespace FEI
open Cube
variable {a b : Cube}

def fav (f : Fn a) := max (avg f) (1 - avg f)
def grow (f : Fn a) (g : Fn b) :=
  if 1/2 ≤ avg f then f ⊗ₓ g else join f g

theorem fav_lb (f : Fn a) : 1/2 ≤ fav f := by
  unfold fav
  rcases le_total (1/2) (avg f) with h|h
  · exact h.trans (le_max_left _ _)
  · exact le_max_of_le_right (by linarith)

theorem grow_tree {f : Fn a} {g : Fn b} (hf : Tree f) (hg : Tree g) : Tree (grow f g) := by
  unfold grow
  split
  · exact hf.and hg
  · exact hf.or hg

theorem or_stats {f : Fn a} {g : Fn b} (hf : Boolean f) (hg : Boolean g)
    (hp : avg f < 1) (hq : avg g < 1) :
    avg (join f g) = 1 - (1 - avg f) * (1 - avg g) ∧
    I (join f g) = (1 - avg g) * I f + (1 - avg f) * I g ∧
    plus (join f g) = (1 - avg g) * plus f + (1 - avg f) * plus g +
      (1 - avg f) * (1 - avg g) * (avg g * I f + avg f * I g) := by
  have P : 0 < avg (neg f) := by rw [avg_neg]; linarith
  have Q : 0 < avg (neg g) := by rw [avg_neg]; linarith
  simp only [join, avg_neg, avg_tensor, (neg_stats _).2, (neg_stats _).1,
    and_I hf.neg hg.neg, and_plus hf.neg hg.neg P Q, sub_sub_cancel, and_self]

def full : ℕ → Cube
  | 0 => bit
  | h+1 => full h ⊗ᶜ full h

def balanced : (h : ℕ) → Fn (full h)
  | 0 => lit
  | h+1 => grow (balanced h) (balanced h)

theorem full_n (h : ℕ) : (full h).n = 2^h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [full,n,ih,pow_succ]; omega

theorem balanced_tree (h : ℕ) : Tree (balanced h) := by
  induction h with
  | zero => exact Tree.leaf
  | succ h ih => exact grow_tree ih ih

theorem grow_same {f : Fn a} (hf : Boolean f) (hl : 0 < avg f) (hu : avg f < 1) :
    fav (grow f f) = max (fav f ^ 2) (1 - fav f ^ 2) ∧
    I (grow f f) = 2 * fav f * I f ∧
    plus (grow f f) = 2 * fav f * (plus f + fav f * (1 - fav f) * I f) := by
  unfold grow fav
  split
  next h =>
    rw [max_eq_left (show 1 - avg f ≤ avg f by linarith), avg_tensor,
      and_I hf hf, and_plus hf hf hl hl]
    constructor
    · rw [sq]
    constructor <;> ring
  next h =>
    obtain ⟨h₁,h₂,h₃⟩ := or_stats hf hf hu hu
    rw [max_eq_right (show avg f ≤ 1 - avg f by linarith), h₁, h₂, h₃, sub_sub_cancel]
    constructor
    · rw [sq, max_comm]
    constructor <;> ring

theorem balanced_fav (h : ℕ) : fav (balanced h) ≤ 3/4 := by
  induction h with
  | zero => change fav lit ≤ _; unfold fav; rw [literal.1]; norm_num
  | succ h ih =>
    have ⟨p,q⟩ := max_le_iff.mp ih
    change fav (grow (balanced h) (balanced h)) ≤ _
    rw [(grow_same (balanced_tree h).boolean (by linarith) (by linarith)).1]
    have := fav_lb (balanced h)
    apply max_le <;> nlinarith

theorem balanced_step (h : ℕ) :
    fav (balanced (h+1)) = max (fav (balanced h) ^ 2) (1 - fav (balanced h) ^ 2) ∧
    I (balanced (h+1)) = 2 * fav (balanced h) * I (balanced h) ∧
    plus (balanced (h+1)) = 2 * fav (balanced h) *
      (plus (balanced h) + fav (balanced h) * (1 - fav (balanced h)) * I (balanced h)) := by
  have ⟨p,q⟩ := max_le_iff.mp (balanced_fav h)
  exact grow_same (balanced_tree h).boolean (by linarith) (by linarith)

theorem balanced_pos (h : ℕ) : 0 < I (balanced h) := by
  induction h with
  | zero => change 0 < I lit; rw [literal.2.1]; norm_num
  | succ h ih =>
    rw [(balanced_step h).2.1]
    have := fav_lb (balanced h)
    exact mul_pos (by linarith) ih

theorem balanced_lower (h : ℕ) :
    (3/16 : ℝ) * h * I (balanced h) ≤ plus (balanced h) := by
  induction h with
  | zero => simp [plus_nn]
  | succ h ih =>
    have hp := fav_lb (balanced h)
    have hq := balanced_fav h
    have hu : 3/16 ≤ fav (balanced h) * (1 - fav (balanced h)) := by nlinarith
    rw [(balanced_step h).2.1, (balanced_step h).2.2, Nat.cast_succ]
    have hi := mul_le_mul_of_nonneg_right hu (I_nn (balanced h))
    have hj := mul_le_mul_of_nonneg_left (add_le_add ih hi)
      (show 0 ≤ 2 * fav (balanced h) by linarith)
    linarith

theorem tree_family (h : ℕ) :
    (full h).n = 2^h ∧ Tree (balanced h) ∧ 0 < I (balanced h) ∧
    (3/16 : ℝ) * h * I (balanced h) ≤ M (balanced h) :=
  ⟨full_n h, balanced_tree h, balanced_pos h,
    (balanced_lower h).trans (plus_le_M (balanced_tree h).boolean)⟩

theorem tree_unbounded (C : ℝ) :
    ∃ (a : Cube) (f : Fn a), Tree f ∧ 0 < I f ∧ C * I f < M f := by
  obtain ⟨h,hh⟩ := exists_nat_gt (16 * C / 3)
  obtain ⟨_,ht,hi,hm⟩ := tree_family h
  exact ⟨_,_,ht,hi,(mul_lt_mul_of_pos_right (by linarith : C < (3/16 : ℝ) * h) hi).trans_le hm⟩

private theorem double_growth (p : ℝ) (hp : 1/2 ≤ p) :
    2 ≤ (4*p*max (p^2) (1-p^2))^2 := by
  rcases le_total (p^2) (1-p^2) with h|h
  · rw [max_eq_right h]
    have hn : 1/4 ≤ p^2 := by nlinarith
    have hu : p^2 ≤ 1/2 := by linarith
    have hv : 0 ≤ -8*(p^2)^2 + 12*p^2 - 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hu)]
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 1-2*p^2) hv]
  · rw [max_eq_left h]
    have hn : 1/2 ≤ p^2 := by linarith
    have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hn 3
    nlinarith only [ht]

theorem balanced_two (h : ℕ) :
    2 * I (balanced h)^2 ≤ I (balanced (h+2))^2 := by
  rw [(balanced_step (h+1)).2.1, (balanced_step h).2.1, (balanced_step h).1]
  have H := mul_le_mul_of_nonneg_right (double_growth _ (fav_lb (balanced h)))
    (sq_nonneg (I (balanced h)))
  linarith only [H]

theorem balanced_four (h : ℕ) : 2 * I (balanced h) ≤ I (balanced (h+4)) := by
  have H : (2 * I (balanced h))^2 ≤ (I (balanced (h+4)))^2 := by
    linarith only [balanced_two h, balanced_two (h+2)]
  exact le_of_sq_le_sq H (I_nn _)

theorem balanced_big (h : ℕ) : (2:ℝ)^h ≤ I (balanced (4*h)) := by
  induction h with
  | zero => change (2:ℝ)^0 ≤ I lit; rw [literal.2.1,pow_zero]
  | succ h ih =>
    rw [Nat.mul_succ, pow_succ, mul_comm]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)).trans (balanced_four _)

end FEI
