import Grothendieck.LayerBounds
import Grothendieck.CompactCoefficients

open Finset Polynomial
open scoped Polynomial
namespace Grothendieck.Harmonic

def linearStep (bits : ℕ) (constant slope w : ℤ) := constant*w+((slope*w) <<< bits)

private theorem linearStep_eq (bits den a : ℕ) (neg : Bool) (w : ℤ) :
    linearStep bits (linearConstant den a neg) (linearSlope a neg) w=
    (linearCov den a neg).eval (2^bits)*w := by
  simp only [linearStep,linearCov_eq,eval_add,eval_C,eval_mul,eval_X,Int.shiftLeft_eq]
  ring

def layerState (mask : ℕ) (p q : ℤ → ℤ) (f : ℕ → ℤ) : ℕ → ℕ → ℤ×ℤ
  | 0,_ => (0,1)
  | n+1,d =>
    let tail := layerState mask p q f n (d+1)
    (lowBits mask (p tail.1+f d*tail.2),lowBits mask (q tail.2))

private theorem layerState_correct (b : ℕ) (x y : ℤ) (p q : ℤ → ℤ)
    (hp : ∀ w,p w=x*w) (hq : ∀ w,q w=y*w) (f : ℕ → ℤ) (n d : ℕ) :
    let S := layerState (2^b-1) p q f n d
    (S.1 ≡ ∑ i∈range n,f (d+i)*x^i*y^(n-(i+1)) [ZMOD 2^b]) ∧ (S.2 ≡ y^n [ZMOD 2^b]) := by
  induction n generalizing d with
  | zero => simp [layerState]
  | succ n ih =>
    obtain ⟨hl,hr⟩ := ih (d+1)
    simp only [layerState,lowBits_eq,hp,hq]
    constructor
    · apply (Int.mod_modEq _ _).trans (((hl.mul_left x).add (hr.mul_left (f d))).trans _)
      apply congrArg (·%((2:ℤ)^b))
      rw [sum_range_succ',mul_sum]
      simp only [Nat.add_zero,pow_zero,mul_one,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [show d+1+i=d+(i+1) by omega,pow_succ]
      ring
    · exact (Int.mod_modEq _ _).trans ((hr.mul_left y).trans (by rw [pow_succ']))

def fastColumnEnergy (cols : Array ℤ) (d e : ℕ) : ℤ :=
  if (d+e)%2=1 then ((cols[e]?.getD 0) >>> (200*(d/2)))%(2^200) else 0

theorem fastColumnEnergy_eq (cols : Array ℤ) (d e : ℕ) : fastColumnEnergy cols d e=(columnEnergy cols d e:ℤ) := by
  unfold fastColumnEnergy columnEnergy columnTicks
  split
  · rw [getDigit,sub_zero,tickRadix,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  · rfl

def geometricBias (B bias : ℤ) (n : ℕ) := bias*(B^n-1)/(B-1)

theorem geometricBias_eq {B : ℤ} (hb : B≠1) (bias : ℤ) (n : ℕ) : geometricBias B bias n=offset B bias n := by
  have hh (i : ℕ) : offset B bias i*(B-1)=bias*(B^i-1) := by
    induction i with
    | zero => simp [offset]
    | succ i ih =>
      rw [offset,pow_succ]
      linear_combination B*ih
  rw [geometricBias,← hh,Int.mul_ediv_cancel _ (sub_ne_zero.mpr hb)]

def layerWord (c : CovNumbers) (cols : Array ℤ) (cut j : ℕ) : ℤ :=
  let t := 2*j+1
  let size := cut-j
  let bits := angularBits c.den t
  let mask : ℕ := 2^(bits*size)-1
  let p := linearStep bits (linearConstant c.den c.p false) (linearSlope c.p false)
  let q := linearStep bits (linearConstant c.den c.q c.neg) (linearSlope c.q c.neg)
  let state := layerState mask p q (fun d => fastColumnEnergy cols d (t-d)) (t+1) 0
  lowBits mask (state.1+geometricBias (2^bits) (2^(bits-1)) size)

theorem layerWord_digit (c : CovNumbers) (hp : c.p≤c.den) (hq : c.q≤c.den) (cols : Array ℤ) {cut j n : ℕ}
    (hj : j<cut) (hcut : cut≤610) (hn : n<cut-j) :
    let bits := angularBits c.den (2*j+1)
    getDigit (2^bits) (2^(bits-1)) (layerWord c cols cut j) n=(layer c cols j).coeff n := by
  intro bits
  let t := 2*j+1
  let B : ℤ := 2^bits
  let bias : ℤ := 2^(bits-1)
  let M := (2:ℤ)^(bits*(cut-j))
  let p := linearStep bits (linearConstant c.den c.p false) (linearSlope c.p false)
  let q := linearStep bits (linearConstant c.den c.q c.neg) (linearSlope c.q c.neg)
  let A := linearCov c.den c.p false
  let C := linearCov c.den c.q c.neg
  let f (d : ℕ) := fastColumnEnergy cols d (t-d)
  let st := layerState (2^(bits*(cut-j))-1) p q f (t+1) 0
  have hm : B^(cut-j)=M := by dsimp [B,M]; rw [pow_mul]
  have hs : st.1 ≡ (layer c cols j).eval B [ZMOD M] := by
    have hh := (layerState_correct (bits*(cut-j)) (A.eval B) (C.eval B) p q
      (linearStep_eq bits _ _ false) (linearStep_eq bits _ _ c.neg) f (t+1) 0).1
    apply hh.trans
    apply congrArg (·%M)
    simp only [layer,homogeneous,eval_finsetSum,eval_mul,eval_C,eval_pow,f,fastColumnEnergy_eq,
      Nat.zero_add,Nat.succ_sub_succ_eq_sub,A,C,t]
    apply sum_congr rfl
    intro i _
    ring
  have hb : (1:ℤ)<B := one_lt_pow₀ (by decide) (by unfold bits angularBits; omega)
  have he : layerWord c cols cut j=((layer c cols j).eval B+offset B bias (cut-j))%B^(cut-j) := by
    change lowBits (2^(bits*(cut-j))-1) (st.1+geometricBias B bias (cut-j))=_
    rw [lowBits_eq,geometricBias_eq (ne_of_gt hb),hm]
    exact (hs.add_right _).eq
  rw [he]
  exact packedPolynomial_digit B bias (lt_trans (by decide) hb) (layer c cols j) (cut-j)
    (fun i _ => layer_digit_bound c hp hq cols (by omega) i) ⟨n,hn⟩

end Grothendieck.Harmonic
