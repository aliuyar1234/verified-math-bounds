module

public import FEI.Code
public import FEI.Majority

/-! The gap reference from §3.5. The proof of the Kraft inequality
propagates a bound on all possible continuations through the two blocks
of a product. There is no cutoff on dimension or on the gaps. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube Finset Real
open scoped Classical
variable {a : Cube}

def tailGap : ℕ → ℝ
  | 0 => 1
  | 1 => 1/2
  | 2 => 1/3
  | d+3 =>
      let j := d/2+2
      if d%2 = 0 then 2/3 * central j else (central j + central (j+1))/3

def qGap (d : ℕ) := tailGap d - tailGap (d+1)

theorem central_positive (j : ℕ) : 0 < central j :=
  div_pos (by exact_mod_cast Nat.centralBinom_pos j) (by positivity)

theorem tailGap_nn (d : ℕ) : 0 ≤ tailGap d := by
  match d with
  | 0 | 1 | 2 => norm_num [tailGap]
  | d+3 =>
    have h := central_positive (d/2+2)
    have h' := central_positive (d/2+2+1)
    rw [tailGap]
    split <;> positivity

theorem qGap_first : qGap 0 = 1/2 ∧ qGap 1 = 1/6 ∧ qGap 2 = 1/12 := by
  norm_num [qGap,tailGap,central,Nat.centralBinom_eq_two_mul_choose,Nat.choose]

theorem qGap_tail (d : ℕ) :
    qGap (d+3) = central (d/2+2) / (6*((d/2+2 : ℕ)+1 : ℝ)) := by
  let j := d/2+2
  have he : qGap (d+3) = (central j - central (j+1))/3 := by
    rw [qGap,show d+3+1 = d+1+3 by omega,tailGap,tailGap]
    by_cases h : d%2 = 0
    · simp [h,show (d+1)%2 ≠ 0 by omega,show (d+1)/2 = d/2 by omega,j]; ring
    · simp [h,show (d+1)%2 = 0 by omega,show (d+1)/2 = d/2+1 by omega,j,
        show d/2+1+2 = d/2+2+1 by omega]; ring
  rw [he]
  change _ = central j / (6*((j:ℝ)+1))
  rw [eq_div_iff (by positivity)]
  linarith only [central_step j]

theorem qGap_pos (d : ℕ) : 0 < qGap d := by
  match d with
  | 0 => rw [qGap_first.1]; norm_num
  | 1 => rw [qGap_first.2.1]; norm_num
  | 2 => rw [qGap_first.2.2]; norm_num
  | d+3 => rw [qGap_tail]; exact div_pos (central_positive _) (by positivity)

/-- Number of unselected bits after scanning a block, starting with d. -/
def skipCount : (a : Cube) → ℕ → a.X → ℕ
  | unit, d, _ => d
  | bit, d, s => if s = true then 0 else d+1
  | pair a b, d, (s,t) => skipCount b (skipCount a d s) t

def gapLength : (a : Cube) → ℕ → Fn a
  | unit, _, _ => 0
  | bit, d, s => if s = true then -log (qGap d) else 0
  | pair a b, d, (s,t) => gapLength a d s + gapLength b (skipCount a d s) t

def codeWeight (v : ℝ) (a : Cube) (d : ℕ) : Fn a :=
  fun s => exp (a.size s * log (1-v) - gapLength a d s)

theorem codeWeight_zero (v : ℝ) (a : Cube) (d : ℕ) : codeWeight v a d a.nil = 1 := by
  have he (c : Cube) (j : ℕ) : gapLength c j c.nil = 0 := by
    induction c generalizing j with
    | unit => rfl
    | bit => rfl
    | pair l r hl hr => simp [gapLength,nil,hl,hr]
  simp [codeWeight,he]

private theorem continuation {v : ℝ} (hv : 0 < v) (hu : v < 1)
    (a : Cube) (d : ℕ) (Z : ℕ → ℝ) (hz : ∀ i, Z i ≤ 1 + (1-v)/v*tailGap i) :
    ∑ s, codeWeight v a d s * Z (skipCount a d s) ≤ 1 + (1-v)/v*tailGap d := by
  induction a generalizing d Z with
  | unit => rw [sum_unit]; simpa [codeWeight,size,gapLength,skipCount] using hz d
  | bit =>
    rw [sum_bit]
    have hq := qGap_pos d
    have hh := sub_pos.mpr hu
    have he : exp (log (1-v) + log (qGap d)) = (1-v)*qGap d := by
      rw [exp_add,exp_log hh,exp_log hq]
    simp [codeWeight,skipCount,size,gapLength,he]
    have h₀ : Z 0 ≤ 1/v := by
      apply (hz 0).trans
      rw [tailGap,mul_one]
      field_simp
      linarith
    have ht := mul_le_mul_of_nonneg_left h₀ (mul_pos hh hq).le
    unfold qGap at *
    simp only [div_eq_mul_inv] at ht hz ⊢
    linarith only [ht,hz (d+1)]
  | pair a b ha hb =>
    rw [sum_pair]
    let F (i : ℕ) := ∑ t, codeWeight v b i t * Z (skipCount b i t)
    apply le_trans _ (ha d F fun i => hb i Z hz)
    apply sum_le_sum
    intro s _
    unfold F
    rw [mul_sum]
    apply sum_le_sum
    intro t _
    simp only [codeWeight,size,skipCount,gapLength]
    rw [show (a.size s+b.size t)*log (1-v) -
      (gapLength a d s+gapLength b (skipCount a d s) t) =
      (a.size s*log (1-v)-gapLength a d s) +
        (b.size t*log (1-v)-gapLength b (skipCount a d s) t) by ring,exp_add,mul_assoc]

theorem gap_kraft (a : Cube) : Kraft (gapLength a 0) := by
  intro v hv hu
  have hp := sub_pos.mpr hu
  have h := continuation hv hu a 0 (fun _ => 1) (fun d =>
    le_add_of_nonneg_right (mul_nonneg (div_nonneg hp.le hv.le) (tailGap_nn d)))
  simp only [mul_one,tailGap] at h
  have he (s : a.X) : exp (codeLog (gapLength a 0) v s) =
      v/(1-v) * codeWeight v a 0 s := by
    unfold codeLog codeWeight
    rw [show log v + (a.size s - 1) * log (1-v) - gapLength a 0 s =
        log (v/(1-v)) + (a.size s * log (1-v) - gapLength a 0 s) by
          rw [log_div hv.ne' hp.ne']; ring,
        exp_add,exp_log (div_pos hv hp)]
  have he' : (∑ s, if s = a.nil then 0 else exp (codeLog (gapLength a 0) v s)) + v/(1-v)
      = v/(1-v) * ∑ s, codeWeight v a 0 s := by
    have hi : (∑ s : a.X, if s = a.nil then v/(1-v) else 0) = v/(1-v) := by simp
    rw [← hi,← sum_add_distrib,hi,mul_sum]
    apply sum_congr rfl
    intro s _
    by_cases hs : s = a.nil <;> simp [hs,he,codeWeight_zero]
  have hb := mul_le_mul_of_nonneg_left h (div_pos hv hp).le
  rw [← he',mul_add,mul_one,div_mul_div_cancel₀ hp.ne',div_self hv.ne'] at hb
  linarith

end FEI
