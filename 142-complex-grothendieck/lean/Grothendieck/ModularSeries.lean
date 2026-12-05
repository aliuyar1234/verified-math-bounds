import Grothendieck.PackedHelper

open Finset Polynomial
open scoped Polynomial
namespace Grothendieck.Harmonic

def hornerMod (modulus : ℤ) (step : ℤ → ℤ) (coeffs : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0,_ => 0
  | n+1,d => (coeffs d+step (hornerMod modulus step coeffs n (d+1)))%modulus

theorem hornerMod_correct (modulus z : ℤ) (step : ℤ → ℤ) (hs : ∀ w, step w ≡ z*w [ZMOD modulus])
    (c : ℕ → ℤ) (n d : ℕ) :
    hornerMod modulus step c n d ≡ ∑ j∈range n,c (d+j)*z^j [ZMOD modulus] := by
  induction n generalizing d with
  | zero => simp [hornerMod]
  | succ n ih =>
    rw [hornerMod,sum_range_succ']
    apply (Int.mod_modEq _ _).trans
    have hh := (hs (hornerMod modulus step c n (d+1))).trans ((ih (d+1)).mul_left z)
    apply ((Int.ModEq.refl (c d)).add hh).trans
    apply congrArg (·%modulus)
    simp only [mul_sum,pow_succ,pow_zero,mul_one,Nat.add_zero]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show d+1+i=d+(i+1) by omega]
    ring

def fastCentral : ℕ → ℕ
  | 0 => 1
  | j+1 => 2*(2*j+1)*fastCentral j/(j+1)

theorem fastCentral_eq (j : ℕ) : fastCentral j=j.centralBinom := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [fastCentral,ih,← Nat.succ_mul_centralBinom_succ,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

def scalarInt (d : ℕ) : ℕ :=
  if d%2=1 then let j := d/2; let b := fastCentral j; b*(b/(j+1)) else 0

def helperCode (modulus : ℤ) (step : ℤ → ℤ) (den N : ℕ) : ℤ :=
  hornerMod modulus step (fun d => scalarInt d*(4*(den:ℤ))^(N-d)) (N+1) 0

theorem helperCode_correct (M B : ℤ) (T : ℤ[X]) (step : ℤ → ℤ)
    (hs : ∀ w, step w ≡ T.eval B*w [ZMOD M]) (den N : ℕ) :
    helperCode M step den N ≡ (helperIntegerPolynomial T den N).eval B [ZMOD M] := by
  have hh := hornerMod_correct M (T.eval B) step hs (fun d => scalarInt d*(4*(den:ℤ))^(N-d)) (N+1) 0
  simpa only [helperCode,helperIntegerPolynomial,scalarInt,Pure.integerScalar,fastCentral_eq,Nat.zero_add,
    eval_finsetSum,eval_mul,eval_C,eval_pow] using hh

end Grothendieck.Harmonic
