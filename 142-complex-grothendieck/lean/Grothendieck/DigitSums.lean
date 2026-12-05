import Grothendieck.EnergyLines

open Finset
namespace Grothendieck.Harmonic

theorem digit_succ_div (B : ℤ) (hb : 0<B) (w : ℤ) (j : ℕ) :
    getDigit B 0 (w/B) j=getDigit B 0 w (j+1) := by
  simp only [getDigit,pow_succ',Int.ediv_ediv_of_nonneg hb.le]

theorem sum_digits {I : Type*} [Fintype I] (B : ℤ) (hb : 0<B) (f : I → ℤ) (n : ℕ)
    (hc : ∀ j≤n, ∑ i, getDigit B 0 (f i) j<B) :
    getDigit B 0 (∑ i,f i) n=∑ i,getDigit B 0 (f i) n := by
  induction n generalizing f with
  | zero =>
    simp only [getDigit,pow_zero,Int.ediv_one,sub_zero] at hc ⊢
    have hz : 0≤∑ i,(f i)%B := sum_nonneg fun i _ => Int.emod_nonneg _ hb.ne'
    have hsum : ∑ i, f i=(∑ i, f i%B)+B*∑ i,f i/B := by
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => (Int.emod_add_mul_ediv _ _).symm
    rw [hsum,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hz (by simpa using hc 0 (by omega))]
  | succ n ih =>
    have hsum : ∑ i, f i=(∑ i, f i%B)+B*∑ i,f i/B := by
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => (Int.emod_add_mul_ediv _ _).symm
    have hz : 0≤∑ i,(f i)%B := sum_nonneg fun i _ => Int.emod_nonneg _ hb.ne'
    have hu : ∑ i,(f i)%B<B := by simpa [getDigit] using hc 0 (by omega)
    have hdiv : (∑ i,f i)/B=∑ i,f i/B := by
      rw [hsum,Int.add_mul_ediv_left _ _ hb.ne',Int.ediv_eq_zero_of_lt hz hu,zero_add]
    rw [← digit_succ_div B hb,hdiv,ih (fun i => f i/B)]
    · simp only [digit_succ_div B hb]
    · intro j hj
      simpa only [digit_succ_div B hb] using hc (j+1) (by omega)

theorem shift_digit {B : ℤ} (hb : 0<B) (w : ℤ) (d n : ℕ) :
    getDigit B 0 (w*B^d) n=if d≤n then getDigit B 0 w (n-d) else 0 := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,← mul_assoc]
    cases n with
    | zero => simp [getDigit]
    | succ n =>
      rw [← digit_succ_div B hb,Int.mul_ediv_cancel _ hb.ne',ih]
      simp

theorem energyLine_bounds (m v h n u : ℕ) (w : ℤ) :
    0≤energyLine m v h n u w ∧ energyLine m v h n u w<tickRadix^n := by
  induction n generalizing u w with
  | zero => norm_num [energyLine]
  | succ n ih =>
    have hq := quantizedEnergy_small w 0 u m v h
    simp only [getDigit,pow_zero,Int.ediv_one] at hq
    have := ih (u+1) (w/productRadix)
    have hpos : (0:ℤ)<tickRadix := by decide
    have ht := mul_le_mul_of_nonneg_left (show energyLine m v h n (u+1) (w/productRadix)≤tickRadix^n-1 by omega) hpos.le
    rw [energyLine,pow_succ']
    constructor
    · exact add_nonneg (Int.natCast_nonneg _) (mul_nonneg hpos.le this.1)
    · linarith

theorem energyLine_digit_small (m v h n u : ℕ) (w : ℤ) (j : ℕ) :
    0≤getDigit tickRadix 0 (energyLine m v h n u w) j ∧
      getDigit tickRadix 0 (energyLine m v h n u w) j<2^193 := by
  by_cases hj : j<n
  · rw [show getDigit tickRadix 0 (energyLine m v h n u w) j=_ from energyLine_digit m v h n u w ⟨j,hj⟩]
    exact ⟨Int.natCast_nonneg _,quantizedEnergy_digit_bound ..⟩
  · have hb := energyLine_bounds m v h n u w
    have hbig : tickRadix^n≤tickRadix^j :=
      pow_le_pow_right₀ (by decide : (1:ℤ)≤tickRadix) (by omega)
    simp only [getDigit,Int.ediv_eq_zero_of_lt hb.1 (hb.2.trans_le hbig),Int.zero_emod,sub_zero]
    exact ⟨le_rfl,by decide⟩

end Grothendieck.Harmonic
