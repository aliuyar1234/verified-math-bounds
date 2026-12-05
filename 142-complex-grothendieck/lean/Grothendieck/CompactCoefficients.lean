import Grothendieck.HelperWords
import Grothendieck.SpectralWitness
import Grothendieck.StoredInteger

namespace Grothendieck.Harmonic

structure DigitVector where
  bits : ℕ
  denominator : ℕ
  word : ℤ

def DigitVector.digit (v : DigitVector) (n : ℕ) : ℤ :=
  (v.word >>> (v.bits*n))%(2:ℤ)^v.bits-2^(v.bits-1)

theorem DigitVector.digit_eq (v : DigitVector) (n : ℕ) :
    v.digit n=getDigit (2^v.bits) (2^(v.bits-1)) v.word n := by
  simp only [DigitVector.digit,getDigit,Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

def DigitVector.value (v : DigitVector) (n : ℕ) : ℚ := (v.digit n:ℚ)/v.denominator

def compactGrid : ℕ := 2^80
def DigitVector.tick (v : DigitVector) (n : ℕ) : ℤ := ((v.digit n) <<< 80)/(v.denominator:ℤ)

theorem DigitVector.tick_error (v : DigitVector) (h : 0<v.denominator) (n : ℕ) :
    |v.value n-(v.tick n:ℚ)/compactGrid|≤1/(compactGrid:ℚ) := by
  let d : ℤ := v.denominator
  let a := v.digit n
  let z := a*(compactGrid:ℤ)
  have hd : 0<d := by dsimp [d]; exact_mod_cast h
  have hh : z%d+d*(z/d)=z := Int.emod_add_mul_ediv _ _
  have ht : v.tick n=z/d := by simp only [DigitVector.tick,z,d,a,compactGrid,Int.shiftLeft_eq,Nat.cast_pow,Nat.cast_ofNat]
  have hg : (0:ℚ)<compactGrid := by norm_num [compactGrid]
  have hdq : (0:ℚ)<d := by exact_mod_cast hd
  have he : v.value n-(v.tick n:ℚ)/compactGrid=(z%d:ℤ)/((d:ℚ)*compactGrid) := by
    change (a:ℚ)/d-(v.tick n:ℚ)/compactGrid=_
    rw [ht]
    have hc := (Int.cast_inj (α:=ℚ)).2 hh
    simp only [Int.cast_add,Int.cast_mul] at hc
    change _ = (z:ℚ) at hc
    have hz : (z:ℚ)=(a:ℚ)*compactGrid := by simp [z]
    rw [hz] at hc
    field_simp [hdq.ne',hg.ne']
    linarith
  rw [he,abs_of_nonneg (div_nonneg (by exact_mod_cast Int.emod_nonneg z hd.ne') (mul_nonneg hdq.le hg.le))]
  have hl : (↑(z%d):ℚ)≤d := by exact_mod_cast (Int.emod_lt_of_pos z hd).le
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_one hdq).2 hl) hg.le

def HelperEncoding.vector {cs : Array ℚ} {pos : Bool} (encoding : HelperEncoding cs pos) : DigitVector :=
  ⟨helperBits (helperDen cs) 719,(4*helperDen cs)^719,encoding.word⟩

theorem HelperEncoding.vector_value {cs : Array ℚ} {pos : Bool} (encoding : HelperEncoding cs pos) (n : ℕ) :
    encoding.vector.value n=encoding.factor n := by
  simp only [DigitVector.value,DigitVector.digit_eq,HelperEncoding.vector,HelperEncoding.factor,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat]

def angularVector (c : CovNumbers) (cut : ℕ) (word : ℤ) : DigitVector :=
  ⟨angularBits c.den (2*cut-1),c.den^(2*cut-1)*energyGrid,word⟩

theorem angularVector_value (c : CovNumbers) (cut : ℕ) (word : ℤ) (n : ℕ) :
    (angularVector c cut word).value n=angularRead c cut word n := by
  simp only [angularVector,DigitVector.value,DigitVector.digit_eq,angularRead,Nat.cast_mul,Nat.cast_pow]

structure CompactVector (input : DigitVector) (count : ℕ) where
  ticks : Array ℤ
  checked : ∀ i : Fin count,ticks[i.val]?.getD 0=input.tick (2*i.val+1)

theorem CompactVector.error {input : DigitVector} {count : ℕ} (a : CompactVector input count)
    (h : 0 < input.denominator) {k : ℕ} (hk : k<count) :
    |input.value (2*k+1)-((a.ticks[k]?.getD 0:ℤ):ℚ)/compactGrid|≤1/(compactGrid:ℚ) := by
  rw [a.checked ⟨k,hk⟩]
  exact input.tick_error h _

end Grothendieck.Harmonic
