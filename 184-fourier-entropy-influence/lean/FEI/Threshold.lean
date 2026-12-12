module

public import FEI.Majority
public import FEI.Trees

@[expose] public section


/-! Positive weighted thresholds with unbounded spectral-superset ratio. -/
noncomputable section
namespace FEI
open Finset Cube
open scoped Classical
variable {a : Cube}

theorem PositiveThreshold.boolean {f : Fn a} (hf : PositiveThreshold f) : Boolean f := by
  obtain ⟨w,t,_,hw⟩ := hf
  intro x
  rw [hw]
  split <;> simp

theorem PositiveThreshold.extend_lit {f : Fn a} (hf : PositiveThreshold f) :
    PositiveThreshold (f ⊗ₓ lit) ∧ PositiveThreshold (join f lit) := by
  obtain ⟨w,t,hs,hw⟩ := hf
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun x => |w x - t|) univ_nonempty
  let W := |w y - t| + 1
  have hW : 0 < W := by unfold W; positivity
  have hl (x) : w x < t + W ∧ t ≤ w x + W := by
    have H := hy x (mem_univ _)
    change |w x - t| ≤ |w y - t| at H
    unfold W
    constructor <;> linarith [le_abs_self (w x - t),neg_le_abs (w x - t)]
  constructor
  · refine ⟨_,t+W,hs.pair (Score.single W hW),?_⟩
    rintro ⟨x,z⟩
    cases z <;> simp [tensor,lit,hw,not_le.mpr (hl x).1]
  · refine ⟨_,t,hs.pair (Score.single W hW),?_⟩
    rintro ⟨x,z⟩
    cases z <;> simp [join,neg,tensor,lit,hw,(hl x).2]

theorem PositiveThreshold.grow_lit {f : Fn a} (hf : PositiveThreshold f) :
    PositiveThreshold (grow f lit) := by
  unfold grow
  split
  · exact hf.extend_lit.1
  · exact hf.extend_lit.2

theorem attach_stats {f : Fn a} (hf : Boolean f) :
    I (grow f lit) = I f/2 + fav f ∧ fav f ≤ 1 ∧
    plus f/2 + I f/8 ≤ plus (grow f lit) := by
  have h₁ := hf.bounds.1
  have h₂ := hf.bounds.2
  have hg := Tree.leaf.boolean
  have hb := literal.1
  have hi := I_nn f
  unfold grow fav
  split
  next h =>
    rw [max_eq_left (show 1-avg f ≤ avg f by linarith), and_I hf hg,
      and_plus hf hg (by linarith) (by linarith), hb, literal.2.1, literal.2.2]
    refine ⟨by ring,h₂,?_⟩
    nlinarith
  next h =>
    obtain ⟨_,hd,hm⟩ := or_stats hf hg (by linarith) (by linarith)
    rw [max_eq_right (show avg f ≤ 1-avg f by linarith), hd, hm, hb, literal.2.1, literal.2.2]
    refine ⟨by ring,by linarith,?_⟩
    nlinarith

@[reducible] def extended (a : Cube) : ℕ → Cube
  | 0 => a
  | k+1 => extended a k ⊗ᶜ bit

def attach (f : Fn a) : (k : ℕ) → Fn (extended a k)
  | 0 => f
  | k+1 => grow (attach f k) lit

theorem extended_n (a : Cube) (k : ℕ) : (extended a k).n = a.n + k := by
  induction k with
  | zero => rfl
  | succ k ih => change (extended a k).n + 1 = _; rw [ih]; omega

theorem attach_positive {f : Fn a} (hf : PositiveThreshold f) (k : ℕ) :
    PositiveThreshold (attach f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih.grow_lit

theorem attach_bounds {f : Fn a} (hf : PositiveThreshold f) (k : ℕ) :
    I f ≤ 2^k * I (attach f k) ∧
    2^k * I (attach f k) ≤ I f + 2 * (2^k - 1) ∧
    (k:ℝ) * I f/4 ≤ 2^k * plus (attach f k) := by
  induction k with
  | zero => simp [attach,plus_nn]
  | succ k ih =>
    obtain ⟨hi,hp,hm⟩ := attach_stats (attach_positive hf k).boolean
    have hp' := fav_lb (attach f k)
    have h2 : (0:ℝ) ≤ 2^k := by positivity
    rw [attach,hi,pow_succ,Nat.cast_succ]
    refine ⟨?_,?_,?_⟩
    · linarith only [ih.1,mul_le_mul_of_nonneg_left hp' h2,h2]
    · linarith only [ih.2.1,mul_le_mul_of_nonneg_left hp h2]
    · linarith only [ih.1,ih.2.2,mul_le_mul_of_nonneg_left hm h2]

def voting (d : ℕ) := attach (majority d) d
def voters (d : ℕ) := extended (bits (2 * seedIndex d + 1)) d

theorem threshold_family (d : ℕ) :
    (voters d).n = 2^(2*d+3) + 1 + d ∧ PositiveThreshold (voting d) ∧
    0 < I (voting d) ∧ (d:ℝ)/8 * I (voting d) ≤ M (voting d) := by
  have ht : PositiveThreshold (majority d) := cut_positive _ _
  have hv : PositiveThreshold (voting d) := attach_positive ht d
  have h0 := majority_I d
  rw [pow_succ] at h0
  have h2 : (0:ℝ) < 2^d := by positivity
  obtain ⟨hl,hu,hm⟩ := attach_bounds ht d
  refine ⟨?_,hv,?_,?_⟩
  · rw [voters,extended_n,bits_n,seedIndex,show 2*d+3 = (2*d+2)+1 by omega,pow_succ 2 (2*d+2)]
    omega
  · exact pos_of_mul_pos_right (by linarith : 0 < 2^d * I (attach (majority d) d)) h2.le
  · apply le_trans _ (plus_le_M hv.boolean)
    apply le_of_mul_le_mul_left _ h2
    have he : 2^d * I (attach (majority d) d) ≤ 2 * I (majority d) := by linarith
    unfold voting
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d),hm]

theorem threshold_unbounded (C : ℝ) :
    ∃ (a : Cube) (f : Fn a), PositiveThreshold f ∧ 0 < I f ∧ C * I f < M f := by
  obtain ⟨d,hd⟩ := exists_nat_gt (8 * C)
  obtain ⟨_,ht,hi,hm⟩ := threshold_family d
  exact ⟨_,_,ht,hi,(mul_lt_mul_of_pos_right (by linarith : C < (d:ℝ)/8) hi).trans_le hm⟩
end FEI
