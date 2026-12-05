import Dobrowolski.GramVolume
import Dobrowolski.Certificates.LogIntervals

namespace Dobrowolski.Certificates

open Finset Real

/-- Fixed-point rational logarithms used by the prime-profile tables. -/
def logScale : ℕ := 10^12

def lowerLog (n : ℕ) : ℤ :=
  let e := n.log2
  let u := (n:ℚ)/2^e
  ⌊(e*0.6931471803 + logCenter u 12-logError 12)*logScale⌋

def upperLog (n : ℕ) : ℤ :=
  let e := n.log2
  let u := (n:ℚ)/2^e
  ⌈(e*0.6931471808 + logCenter u 12+logError 12)*logScale⌉

theorem fixed_log_valid {n : ℕ} (hn : 0 < n) :
    (lowerLog n:ℝ) ≤ logScale*log n ∧ logScale*log n ≤ (upperLog n:ℝ) := by
  let e := n.log2
  let u := (n:ℚ)/2^e
  have hp : (0:ℚ) < 2^e := by positivity
  have hb : 1 ≤ u := (one_le_div hp).mpr (by exact_mod_cast Nat.log2_self_le hn.ne')
  have hu : u ≤ 2 := (div_le_iff₀ hp).mpr (by
    have hh := Nat.lt_log2_self (n := n)
    rw [pow_succ,mul_comm] at hh
    exact_mod_cast hh.le)
  have he : (n:ℚ)=2^e*u := by change _ = _*((n:ℚ)/_); field_simp
  have hh := reduced_log_interval (k := 12) he hb hu
  let A : ℚ := e*0.6931471803 + logCenter u 12-logError 12
  let B : ℚ := e*0.6931471808 + logCenter u 12+logError 12
  have hL : (A:ℝ) ≤ log n := by simpa only [Rat.cast_natCast] using hh.1
  have hU : log n ≤ (B:ℝ) := by simpa only [Rat.cast_natCast] using hh.2
  have hl : (lowerLog n:ℚ) ≤ A*logScale := Int.floor_le _
  have hr : B*logScale ≤ (upperLog n:ℚ) := Int.le_ceil _
  have hL' : (lowerLog n:ℝ) ≤ (A:ℝ)*logScale := by exact_mod_cast hl
  have hU' : (B:ℝ)*logScale ≤ (upperLog n:ℝ) := by exact_mod_cast hr
  constructor
  · exact hL'.trans (by simpa only [mul_comm (logScale:ℝ)] using mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) logScale))
  · exact (by simpa only [mul_comm (logScale:ℝ)] using mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg (α := ℝ) logScale) : (logScale:ℝ)*log n ≤ (B:ℝ)*logScale).trans hU'

/-- The state consists of the log Gram denominator and the log of the
factorial ratio of the next derivative. Both transitions are additive. -/
def gramLogs {A : Type*} [AddMonoid A] (l : ℕ → A) : ℕ → A × A
  | 0 => (0,0)
  | j+1 =>
    let (a,b) := gramLogs l j
    (a+l (2*j+1)+b+b,b+l 2+l (2*j+1))

private noncomputable def ratio (j : ℕ) := ((2*j).factorial:ℝ)/j.factorial

private theorem ratio_succ (j : ℕ) : ratio (j+1) = ratio j*(2*(2*j+1:ℝ)) := by
  unfold ratio
  rw [show 2*(j+1)=2*j+1+1 by omega,Nat.factorial_succ (2*j+1),Nat.factorial_succ (2*j),Nat.factorial_succ j]
  push_cast
  field_simp
  ring

theorem gramLogs_exact (j : ℕ) :
    gramLogs (fun n => log (n:ℝ)) j = (log (gramJ j),log (ratio j)) := by
  induction j with
  | zero => simp [gramLogs,gramJ,ratio]
  | succ j ih =>
    have hpos : 0 < ratio j := by dsimp [ratio]; positivity
    rw [gramLogs,ih,ratio_succ,log_mul hpos.ne' (by positivity),log_mul (by norm_num) (by positivity)]
    have hJ : gramJ (j+1) = gramJ j*gramCost j := prod_range_succ _ _
    rw [hJ,log_mul (gramJ_pos _).ne' (gramCost_pos _).ne']
    change (_,_) = (log (gramJ j)+log ((2*(j:ℝ)+1)*(ratio j)^2),_)
    rw [log_mul (by positivity) (pow_ne_zero _ hpos.ne'),log_pow]
    push_cast
    congr 1 <;> ring

/-- Exact integer Gram denominator and factorial ratio. -/
def gramIntegers : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | j+1 =>
    let (a,b) := gramIntegers j
    (a*((2*j+1)*b^2),b*(2*(2*j+1)))

theorem gramIntegers_spec (j : ℕ) :
    ((gramIntegers j).1:ℝ) = gramJ j ∧ ((gramIntegers j).2:ℝ) = ratio j := by
  induction j with
  | zero => simp [gramIntegers,gramJ,ratio]
  | succ j ih =>
    have hJ : gramJ (j+1) = gramJ j*gramCost j := prod_range_succ _ _
    rw [ratio_succ]
    simp only [gramIntegers,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,ih.1,ih.2,
      hJ,gramCost,ratio, and_self]

/-- The integer log tables bound the actual Gram denominator. -/
theorem gramLogs_bounds (j : ℕ) :
    ((gramLogs lowerLog j).1:ℝ) ≤ logScale*log (gramJ j) ∧
      logScale*log (gramJ j) ≤ ((gramLogs upperLog j).1:ℝ) := by
  let l (n : ℕ) := log (n:ℝ)
  have HH (n : ℕ) : ((gramLogs lowerLog n).1:ℝ) ≤ logScale*(gramLogs l n).1 ∧
      logScale*(gramLogs l n).1 ≤ ((gramLogs upperLog n).1:ℝ) ∧
      ((gramLogs lowerLog n).2:ℝ) ≤ logScale*(gramLogs l n).2 ∧
      logScale*(gramLogs l n).2 ≤ ((gramLogs upperLog n).2:ℝ) := by
    induction n with
    | zero => simp [gramLogs]
    | succ n ih =>
      have h := fixed_log_valid (n := 2*n+1) (by omega)
      have h₂ := fixed_log_valid (n := 2) (by decide)
      simp only [gramLogs,Int.cast_add,mul_add]
      dsimp only [l]
      exact ⟨add_le_add (add_le_add (add_le_add ih.1 h.1) ih.2.2.1) ih.2.2.1,
        add_le_add (add_le_add (add_le_add ih.2.1 h.2) ih.2.2.2) ih.2.2.2,
        add_le_add (add_le_add ih.2.2.1 h₂.1) h.1,add_le_add (add_le_add ih.2.2.2 h₂.2) h.2⟩
  have H := HH j
  dsimp only [l] at H
  rw [gramLogs_exact] at H
  exact ⟨H.1,H.2.1⟩

end Dobrowolski.Certificates
