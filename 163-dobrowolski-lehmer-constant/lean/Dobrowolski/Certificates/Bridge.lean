import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Dobrowolski.Certificates

open Finset Real

/-- The ordinary determinant inequality for multiplicity k at one and
multiplicity one at each prime in p. Nonnegative Gram and discriminant
contributions have been dropped. -/
def PrimeDeterminant (x L : ℝ) : Prop :=
  ∀ (p : Finset ℕ) (k : ℕ), 0 < k → (∀ n ∈ p, Nat.Prime n) →
    2*k*(∑ n ∈ p, log n) - ((k:ℝ)^2+p.card)*(x+log ((k:ℝ)+p.card)) ≤
      2*((k:ℝ)+p.card)*(k+(∑ n ∈ p, n : ℕ))*L

structure Stats where
  last : ℕ
  count : ℕ
  total : ℕ
  gain : ℕ
  deriving DecidableEq

def Stats.push (s : Stats) (p j : ℕ) : Stats :=
  ⟨p,s.count+1,s.total+p,s.gain+j⟩

def Supported (s : Stats) : Prop :=
  ∃ ps : Finset ℕ, (∀ p ∈ ps, p.Prime ∧ p ≤ s.last) ∧ ps.card = s.count ∧
    (∑ p ∈ ps, p) = s.total ∧ s.gain*log 2 ≤ 128*(∑ p ∈ ps, log p)

theorem supported_empty : Supported ⟨0,0,0,0⟩ := ⟨∅,by simp⟩

/-- A composite below 100000 has a prime factor at most 317. Testing
coprimality with one fixed factorial makes the kernel replay short. -/
def primeTest (p : ℕ) : Bool :=
  if p ≤ 317 then decide p.Prime else decide (p ≤ 100000 ∧ p.gcd (Nat.factorial 317) = 1)

theorem primeTest_sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hp,hg⟩ := of_decide_eq_true h
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hbound : p.minFac ≤ 317 := by nlinarith
    have hq := Nat.minFac_prime (by omega : p ≠ 1)
    have hdiv := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hq.pos hbound)
    rw [hg, Nat.dvd_one] at hdiv
    exact hq.ne_one hdiv

def checkBlock (s : Stats) : List (ℕ × ℕ) → Option Stats
  | [] => some s
  | (p,j) :: ps =>
    if s.last < p ∧ primeTest p = true ∧ 2^j ≤ p^128 then checkBlock (s.push p j) ps else none

private theorem supported_push {s : Stats} (hs : Supported s) {p j : ℕ}
    (h : s.last < p ∧ p.Prime ∧ 2^j ≤ p^128) : Supported (s.push p j) := by
  obtain ⟨ps,hps,hc,ht,hg⟩ := hs
  have hn : p ∉ ps := fun hp => (hps p hp).2.not_gt h.1
  have hpow : (2:ℝ)^j ≤ (p:ℝ)^128 := by exact_mod_cast h.2.2
  have hl := log_le_log (by positivity) hpow
  rw [log_pow, log_pow] at hl
  refine ⟨insert p ps, ?_, by simp [hn,hc,Stats.push], by simp [hn,ht,Stats.push, Nat.add_comm], ?_⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨h.2.1,le_rfl⟩
    · exact ⟨(hps q hq).1,(hps q hq).2.trans h.1.le⟩
  · simp only [Stats.push, Nat.cast_add, Finset.sum_insert hn]
    norm_num only [Nat.cast_ofNat] at hl
    linarith

theorem checkBlock_sound {s t : Stats} (hs : Supported s) (ps : List (ℕ × ℕ))
    (h : checkBlock s ps = some t) : Supported t := by
  induction ps generalizing s with
  | nil => exact (Option.some.inj h) ▸ hs
  | cons a ps ih =>
    obtain ⟨p,j⟩ := a
    simp only [checkBlock] at h
    split at h
    · rename_i hp
      exact ih (supported_push hs ⟨hp.1,primeTest_sound hp.2.1,hp.2.2⟩) h
    · contradiction

private theorem log_upper {n j : ℕ} (h : n^128 ≤ 2^j) (hn : 0 < n) :
    log n ≤ j*693148/(128*1000000) := by
  have hpow : (n:ℝ)^128 ≤ (2:ℝ)^j := by exact_mod_cast h
  have hlog := log_le_log (by positivity) hpow
  rw [log_pow, log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hj : (0:ℝ) ≤ j := by positivity
  nlinarith only [hlog, mul_nonneg hj (show 0 ≤ (693148:ℝ)/1000000-log 2 by
    linarith [Real.log_two_lt_d9])]

/-- Rational comparison for one interval. The powers of two enclose the
two logarithms without any real arithmetic in the certificate. -/
def bridgeMargin (s : Stats) (a b k ja jS : ℕ) : Prop :=
  let A : ℚ := a
  let K : ℚ := k
  let S : ℚ := K+s.count
  (66190/100000:ℚ)*(ja*693148/(128*1000000*A))^3 * (2*S*(K+s.total)) <
    2*K*(s.gain*693147/(128*1000000)) - (K^2+s.count)*(b+jS*693148/(128*1000000:ℚ))

instance (s : Stats) (a b k ja jS : ℕ) : Decidable (bridgeMargin s a b k ja jS) := by
  unfold bridgeMargin
  infer_instance

theorem bridge_cell {s : Stats} (hs : Supported s) {a b k ja jS : ℕ} (ha : 3 ≤ a)
    (hk : 0 < k) (haz : a^128 ≤ 2^ja) (hSz : (k+s.count)^128 ≤ 2^jS)
    (hnum : bridgeMargin s a b k ja jS) {x L : ℝ} (hd : PrimeDeterminant x L)
    (hl : (a:ℝ) ≤ x) (hu : x ≤ b) :
    (66190/100000:ℝ)*(log x/x)^3 < L := by
  obtain ⟨ps,hps,hc,ht,hg⟩ := hs
  have hdet := hd ps k hk (fun n hn => (hps n hn).1)
  rw [hc,ht] at hdet
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  have hla := log_upper haz (by omega)
  have hlS := log_upper hSz (by omega)
  rw [Nat.cast_add] at hlS
  have hlog : log x/x ≤ ja*693148/(128*1000000*(a:ℝ)) := by
    have hex : exp 1 ≤ (a:ℝ) := by linarith [exp_one_lt_three]
    apply (log_div_self_antitoneOn hex (hex.trans hl) hl).trans
    rw [← div_div]
    exact div_le_div_of_nonneg_right hla (by positivity)
  have hlp : s.gain*693147/(128*1000000:ℝ) ≤ ∑ n ∈ ps, log n := by
    have hmul := mul_le_mul_of_nonneg_left
      (show (693147:ℝ)/1000000 ≤ log 2 by linarith [log_two_gt_d9])
      (show (0:ℝ) ≤ s.gain by positivity)
    linarith
  let D : ℝ := 2*((k:ℝ)+s.count)*(k+s.total)
  have hD : 0 < D := by dsimp [D]; positivity
  have hs0 : 0 ≤ log x/x := div_nonneg (log_nonneg (by linarith)) (by linarith)
  apply (mul_lt_mul_iff_left₀ hD).mp
  have hn : (66190/100000:ℝ)*(ja*693148/(128*1000000*(a:ℝ)))^3 * D <
      2*k*(s.gain*693147/(128*1000000:ℝ)) -
      ((k:ℝ)^2+s.count)*(b+jS*693148/(128*1000000:ℝ)) := by
    dsimp [D]
    dsimp only [bridgeMargin] at hnum
    have hc' := (Rat.cast_lt (K := ℝ)).mpr hnum
    push_cast at hc'
    exact hc'
  calc (66190/100000:ℝ)*(log x/x)^3*D ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ hD.le
         exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hlog 3) (by norm_num)
       _ < _ := hn
       _ ≤ _ := (sub_le_sub (mul_le_mul_of_nonneg_left hlp (by positivity))
         (mul_le_mul_of_nonneg_left (add_le_add hu hlS) (by positivity))).trans hdet
       _ = _ := mul_comm _ _

end Dobrowolski.Certificates
