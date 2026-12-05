import Grothendieck.HomogeneousLayers

open Finset Polynomial
open scoped Polynomial
namespace Grothendieck.Harmonic

def linearConstant (den a : ℕ) (neg : Bool) : ℤ :=
  if neg then (a:ℤ)-den else (den:ℤ)-a

def linearSlope (a : ℕ) (neg : Bool) : ℤ := if neg then (a:ℤ) else -(a:ℤ)

theorem linearCov_eq (den a : ℕ) (neg : Bool) :
    linearCov den a neg=C (linearConstant den a neg)+C (linearSlope a neg)*X := by
  cases neg <;> simp [linearCov,linearConstant,linearSlope]; ring

private theorem linear_bound (P : ℤ[X]) {H : ℤ} (hH : 0≤H) (hp : ∀ i,|P.coeff i|≤H)
    {den a : ℕ} (ha : a≤den) (neg : Bool) (n : ℕ) :
    |(P*linearCov den a neg).coeff n|≤H*(den:ℤ) := by
  let c := linearConstant den a neg
  let s := linearSlope a neg
  have hc : |c|+|s|=(den:ℤ) := by
    have hh : (a:ℤ)≤den := by exact_mod_cast ha
    cases neg <;> simp [c,s,linearConstant,linearSlope,abs_of_nonneg (sub_nonneg.mpr hh),
      abs_of_nonpos (sub_nonpos.mpr hh)]
  have he : P*linearCov den a neg=C c*P+C s*(P*X^1) := by rw [linearCov_eq]; dsimp [c,s]; ring
  have hs : |(P*X^1).coeff n|≤H := by rw [coeff_mul_X_pow']; split <;> simp [hp,hH]
  rw [he,coeff_add,coeff_C_mul,coeff_C_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,← hc,mul_add]
  simpa only [mul_comm H] using add_le_add (mul_le_mul_of_nonneg_left (hp n) (abs_nonneg c))
    (mul_le_mul_of_nonneg_left hs (abs_nonneg s))

private theorem linear_product_bound (c : CovNumbers) (hp : c.p≤c.den) (hq : c.q≤c.den) (d e n : ℕ) :
    |((linearCov c.den c.p false)^d*(linearCov c.den c.q c.neg)^e).coeff n|≤(c.den:ℤ)^(d+e) := by
  have hd (j i : ℕ) : |((linearCov c.den c.p false)^j).coeff i|≤(c.den:ℤ)^j := by
    induction j generalizing i with
    | zero => by_cases hi : i=0 <;> simp [coeff_one,hi]
    | succ j ih =>
      rw [pow_succ,pow_succ]
      exact linear_bound _ (by positivity) ih hp false i
  induction e generalizing n with
  | zero => simpa only [pow_zero,mul_one,Nat.add_zero] using hd d n
  | succ e ih =>
    rw [pow_succ,← mul_assoc,show d+(e+1)=d+e+1 by omega,pow_succ]
    exact linear_bound _ (by positivity) ih hq c.neg n

theorem columnEnergy_bound (cols : Array ℤ) (d e : ℕ) : (columnEnergy cols d e:ℤ)≤2^200 := by
  unfold columnEnergy columnTicks
  split
  · simp only [getDigit,sub_zero,tickRadix]
    have hn := Int.emod_nonneg ((cols[e]?.getD 0)/((2:ℤ)^200)^(d/2)) (by decide : (2:ℤ)^200≠0)
    have hh := Int.emod_lt_of_pos ((cols[e]?.getD 0)/((2:ℤ)^200)^(d/2)) (by decide : 0<(2:ℤ)^200)
    omega
  · decide

theorem layer_bound (c : CovNumbers) (hp : c.p≤c.den) (hq : c.q≤c.den) (cols : Array ℤ) (j n : ℕ) :
    |(layer c cols j).coeff n|≤((2*j+2:ℕ):ℤ)*(2^200*(c.den:ℤ)^(2*j+1)) := by
  let t := 2*j+1
  unfold layer homogeneous
  rw [finsetSum_coeff]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d∈range (t+1),(2:ℤ)^200*(c.den:ℤ)^t := by
      apply sum_le_sum
      intro d hd
      have hh := mem_range.mp hd
      rw [coeff_C_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      apply mul_le_mul (columnEnergy_bound ..) _ (abs_nonneg _) (by positivity)
      simpa only [show d+(2*j+1-d)=t by dsimp [t] at *; omega] using linear_product_bound c hp hq d (2*j+1-d) n
    _ = _ := by simp [t]; omega

theorem layer_digit_bound (c : CovNumbers) (hp : c.p≤c.den) (hq : c.q≤c.den)
    (cols : Array ℤ) {j : ℕ} (hj : j<610) (n : ℕ) :
    let b : ℤ := 2^(angularBits c.den (2*j+1)-1)
    0≤(layer c cols j).coeff n+b ∧ (layer c cols j).coeff n+b<2^(angularBits c.den (2*j+1)) := by
  intro b
  let t := 2*j+1
  have ht : ((2*j+2:ℕ):ℤ)≤2^11 := by exact_mod_cast (show 2*j+2≤2^11 by omega)
  have he := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=c.den))) t
  rw [← pow_mul] at he
  have he' : (c.den:ℤ)^t≤2^((c.den.log2+1)*t) := by exact_mod_cast he
  have hs : ((2*j+2:ℕ):ℤ)*(2^200*(c.den:ℤ)^t)<b := by
    apply lt_of_le_of_lt (mul_le_mul ht (mul_le_mul_of_nonneg_left he' (by positivity)) (by positivity) (by positivity))
    rw [← pow_add,← pow_add]
    apply pow_lt_pow_right₀ (by decide : (1:ℤ)<2)
    dsimp [angularBits,t]
    omega
  have hb : (2:ℤ)^(angularBits c.den t)=2*b := by
    change 2^(angularBits c.den t)=2*2^(angularBits c.den t-1)
    rw [← pow_succ',Nat.sub_add_cancel (by unfold angularBits; omega)]
  have ha := abs_le.mp (layer_bound c hp hq cols j n)
  change 0≤_+b ∧ _+b<2^(angularBits c.den t)
  rw [hb]
  dsimp only [t] at hs
  omega

end Grothendieck.Harmonic
