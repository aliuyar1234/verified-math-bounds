import Dobrowolski.Certificates.GramLogs
import Dobrowolski.Certificates.Bridge
import Dobrowolski.PlainProfile

namespace Dobrowolski.Certificates

open Finset Polynomial Real OrbitDescent

structure PrimeProfile where
  base : ℕ
  entries : List (ℕ × ℕ)
  deriving DecidableEq

namespace PrimeProfile

def support (w : PrimeProfile) := insert 1 (w.entries.map Prod.fst).toFinset
def weight (w : PrimeProfile) (n : ℕ) := if n=1 then w.base else (w.entries.lookup n).getD 0
def mass (w : PrimeProfile) := ∑ p ∈ w.support, w.weight p
def height (w : PrimeProfile) := ∑ p ∈ w.support, w.weight p * p
def squares (w : PrimeProfile) := ∑ p ∈ w.support, w.weight p^2

/-- The arithmetic gain and Gram factors combined as a single integer. -/
def gain (w : PrimeProfile) :=
  ∏ p ∈ w.support, p^(2*w.base*w.weight p)*(gramIntegers (w.weight p)).1

structure Stats where
  mass : ℕ
  height : ℕ
  squares : ℕ
  gainPower : ℕ
  deriving DecidableEq

def checks (w : PrimeProfile) (s : Stats) : Prop :=
  0 < w.base ∧ (∀ p ∈ w.support, p=1 ∨ primeTest p=true) ∧
  w.mass=s.mass ∧ w.height=s.height ∧ w.squares=s.squares ∧ 0 < s.mass ∧ 0 < s.height ∧
  2^s.gainPower*s.mass^s.squares ≤ w.gain

instance (w : PrimeProfile) (s : Stats) : Decidable (w.checks s) := by unfold checks; infer_instance

private theorem index_sum (w : PrimeProfile) {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ i : w.support, f i.val = ∑ n ∈ w.support, f n :=
  (sum_subtype w.support (fun _ => Iff.rfl) f).symm

structure CheckedStats (w : PrimeProfile) (s : Stats) : Prop where
  base_pos : 0 < w.base
  prime : ∀ i ∈ w.support, i ≠ 1 → i.Prime
  mass_eq : ∑ i : w.support, (w.weight i.val:ℝ) = s.mass
  height_eq : ∑ i : w.support, (w.weight i.val:ℝ)*i.val = s.height
  squares_eq : ∑ i : w.support, (w.weight i.val:ℝ)^2 = s.squares
  mass_pos : 0 < (s.mass:ℝ)
  height_pos : 0 < (s.height:ℝ)
  gain_le : (s.gainPower:ℝ)*0.6931471803 ≤
    2*w.base*(∑ i : w.support, (w.weight i.val:ℝ)*log i.val)+
      (∑ i : w.support, log (gramJ (w.weight i.val)))-s.squares*log s.mass

theorem checked_stats {w : PrimeProfile} {s : Stats} (hc : w.checks s) : CheckedStats w s := by
  obtain ⟨hb,hpr,hM,hH,hQ,hm,hh,hG⟩ := hc
  have hp (i : ℕ) (h : i ∈ w.support) (hne : i≠1) : i.Prime :=
    primeTest_sound ((hpr _ h).resolve_left hne)
  have ih (i : ℕ) (h : i ∈ w.support) : 0 < i := by
    by_cases h' : i=1
    · omega
    · exact (hp _ h h').pos
  have h₁ : ∑ i : w.support, (w.weight i.val:ℝ) = s.mass := by
    rw [index_sum w (fun p => (w.weight p:ℝ)),← Nat.cast_sum]
    exact_mod_cast hM
  have h₂ : ∑ i : w.support, (w.weight i.val:ℝ)*i.val = s.height := by
    rw [index_sum w (fun p => (w.weight p:ℝ)*p)]
    exact_mod_cast hH
  have h₃ : ∑ i : w.support, (w.weight i.val:ℝ)^2 = s.squares := by
    rw [index_sum w (fun p => (w.weight p:ℝ)^2)]
    exact_mod_cast hQ
  have hmass : 0 < (s.mass:ℝ) := by exact_mod_cast hm
  have hbound : (2:ℝ)^s.gainPower*(s.mass:ℝ)^s.squares ≤ w.gain := by exact_mod_cast hG
  have hlog := log_le_log (by positivity) hbound
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hlog
  have hx (p : ℕ) (hp' : p ∈ w.support) : 0 < (p:ℝ) := by exact_mod_cast ih _ hp'
  have hg : log (w.gain:ℝ) =
      2*w.base*(∑ p ∈ w.support, (w.weight p:ℝ)*log p) + ∑ p ∈ w.support, log (gramJ (w.weight p)) := by
    simp only [gain,Nat.cast_prod,Nat.cast_mul,Nat.cast_pow,(gramIntegers_spec _).1]
    rw [Real.log_prod (fun p hp' => mul_ne_zero (pow_ne_zero _ (hx p hp').ne') (gramJ_pos _).ne'),mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp'
    rw [log_mul (pow_ne_zero _ (hx p hp').ne') (gramJ_pos _).ne',log_pow]
    push_cast
    ring
  rw [hg] at hlog
  refine ⟨hb,hp,h₁,h₂,h₃,hmass,by exact_mod_cast hh,?_⟩
  rw [index_sum w (fun p => (w.weight p:ℝ)*log p),index_sum w (fun p => log (gramJ (w.weight p)))]
  linarith only [hlog,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) s.gainPower)]

theorem measure_line {w : PrimeProfile} {s : Stats} (hc : w.checks s) {z : K}
    (hi : IsIntegral ℤ z) (hz : z≠0) (hs : PowerSeparated (minpoly ℤ z)) (δ : ℝ)
    (hd : ∀ i : w.support, (minpoly ℤ z).natDegree*δ ≤ log (powerFactor z i.val i.val)) :
    ((s.gainPower:ℝ)*0.6931471803+s.squares*δ-s.squares*log (minpoly ℤ z).natDegree) /
      (2*s.mass*s.height) ≤ log (mahlerMeasure (minpoly ℤ z)) := by
  have facts := checked_stats hc
  have hw : w.weight 1=w.base := by simp [weight]
  have h := ordinary_profile_bound hi hz hs w.support (mem_insert_self ..) facts.prime (fun i => w.weight i.val)
    (hw.symm ▸ facts.base_pos) δ hd
  dsimp only at h
  rw [facts.mass_eq,facts.height_eq,facts.squares_eq,hw] at h
  apply le_trans _ h
  apply div_le_div_of_nonneg_right _ (mul_nonneg (mul_nonneg (by norm_num) facts.mass_pos.le) facts.height_pos.le)
  linarith only [facts.gain_le]

end PrimeProfile
end Dobrowolski.Certificates
