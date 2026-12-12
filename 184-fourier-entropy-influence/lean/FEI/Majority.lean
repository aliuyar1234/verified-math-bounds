module

public import FEI.Slices
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section


noncomputable section
namespace FEI
open Cube

@[reducible] def bits : ℕ → Cube
  | 0 => unit
  | n+1 => bit ⊗ᶜ bits n

theorem bits_n (n : ℕ) : (bits n).n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Cube.n,ih]; omega

def count : (n : ℕ) → (bits n).X → ℕ
  | 0, _ => 0
  | n+1, (z,x) => (if z = true then 1 else 0) + count n x

def cut (n k : ℕ) : Fn (bits n) := fun x => if k ≤ count n x then 1 else 0
def level (n k : ℕ) : Fn (bits n) := fun x => if count n x = k then 1 else 0

theorem count_score (n : ℕ) : Score (a := bits n) (fun x => (count n x : ℝ)) := by
  induction n with
  | zero => simpa [count, bits] using Score.nil
  | succ n ih =>
    convert (Score.single 1 (by norm_num)).pair ih using 1
    funext ⟨z,x⟩
    cases z <;> simp [count,lit]

theorem cut_positive (n k : ℕ) : PositiveThreshold (cut n k) := by
  refine ⟨_, k, count_score n, ?_⟩
  intro x
  simp [cut]

theorem level_mass (n k : ℕ) :
    avg (level n k) = (n.choose k : ℝ) / 2^n := by
  induction n generalizing k with
  | zero =>
    change avg (c := unit) _ = _
    rw [avg_unit]
    cases k <;> simp [level,count]
  | succ n ih =>
    cases k with
    | zero =>
      have he : level (n+1) 0 = mux (level n 0) (fun _ => 0) := by
        funext ⟨z,x⟩
        cases z <;> simp [level, count, mux]
      rw [he, avg_mux, ih, avg_const, pow_succ]
      simp only [Nat.choose_zero_right]
      ring
    | succ k =>
      have he : level (n+1) (k+1) = mux (level n (k+1)) (level n k) := by
        funext ⟨z,x⟩
        cases z <;> simp [level,count,mux,Nat.add_comm]
      rw [he, avg_mux, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

theorem cut_step (n k : ℕ) :
    I (cut (n+1) (k+1)) = (I (cut n (k+1)) + I (cut n k))/2 +
      (n.choose k : ℝ) / 2^n := by
  have he : cut (n+1) (k+1) = mux (cut n (k+1)) (cut n k) := by
    funext ⟨z,x⟩
    cases z <;> simp [cut,count,mux,Nat.add_comm]
  have hd : (fun x => (cut n k x - cut n (k+1) x)^2) = level n k := by
    funext x
    rcases lt_trichotomy (count n x) k with h|h|h
    · simp [cut,level,h.ne,not_le.mpr h,not_le.mpr (Nat.lt_succ_of_lt h)]
    · simp [cut,level,h]
    · simp [cut,level,h.ne',h.le,show k+1 ≤ count n x from h]
  rw [he, I_mux, hd, level_mass]

theorem cut_I (n k : ℕ) :
    I (cut (n+1) (k+1)) = (n+1 : ℝ) * (n.choose k : ℝ) / 2^n := by
  induction n generalizing k with
  | zero =>
    rw [cut_step]
    have h₀ (j : ℕ) : I (cut 0 j) = 0 := by
      change I (a := unit) _ = _
      rw [I_eq,deg,sum_unit]
      simp [size]
    rw [h₀,h₀]
    simp
  | succ n ih =>
    rw [cut_step, ih]
    cases k with
    | zero =>
      have h : cut (n+1) 0 = (fun _ => 1) := by funext x; simp [cut]
      rw [h,I_one]
      simp only [Nat.cast_succ,Nat.choose_zero_right,pow_succ]
      ring
    | succ k =>
      rw [ih,Nat.choose_succ_succ,Nat.cast_add,Nat.cast_succ,pow_succ]
      ring

def central (j : ℕ) : ℝ := (Nat.centralBinom j : ℝ) / 4^j

theorem central_step (j : ℕ) :
    (2*j+2 : ℝ) * central (j+1) = (2*j+1 : ℝ) * central j := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ j)
  push_cast at h
  unfold central
  rw [pow_succ]
  field_simp
  linarith

theorem central_lower (j : ℕ) (hj : 0 < j) : 1 ≤ 4 * (j:ℝ) * central j ^ 2 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [central,Nat.centralBinom_eq_two_mul_choose,Nat.choose]
  | succ j hj ih =>
    have H := congrArg (fun x : ℝ => x^2) (central_step j)
    have h : 0 < (j:ℝ)+1 := by positivity
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ h
    have H' := mul_le_mul_of_nonneg_right ih h.le
    linarith only [H,H',sq_nonneg (central j)]

def seedIndex (d : ℕ) := 2^(2*d+2)
def majority (d : ℕ) := cut (2 * seedIndex d + 1) (seedIndex d + 1)

theorem majority_I (d : ℕ) : (2:ℝ)^(d+1) < I (majority d) := by
  let j := seedIndex d
  have hj : 0 < j := by unfold j seedIndex; positivity
  have hc : 0 < central j := div_pos (by exact_mod_cast Nat.centralBinom_pos j) (by positivity)
  have he : I (majority d) = (2*(j:ℝ)+1) * central j := by
    unfold majority
    rw [cut_I]
    unfold central
    rw [Nat.centralBinom_eq_two_mul_choose, pow_mul]
    push_cast
    norm_num [j,mul_div_assoc]
  have hs : ((2:ℝ)^(d+1))^2 = (j:ℝ) := by
    rw [← pow_mul, show (d+1)*2 = 2*d+2 by omega]
    simp [j,seedIndex]
  have hjr : 0 < (j:ℝ) := by exact_mod_cast hj
  have hx : (2:ℝ)^(d+1) ≤ 2 * (j:ℝ) * central j := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_right (central_lower j hj) hjr.le]
  rw [he,add_mul,one_mul]
  exact hx.trans_lt (lt_add_of_pos_right _ hc)

end FEI
