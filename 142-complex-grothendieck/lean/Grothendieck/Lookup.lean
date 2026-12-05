import Grothendieck.PackedFourier
import Grothendieck.BinnedRule

namespace Grothendieck.Harmonic

def denominator : ℕ := 2*scale^3
def bias : ℤ := 2^55
def radix : ℤ := 2*bias

def packedRow (n : ℕ) : ℤ := packedNumerator radix (coefficients n)+offset radix bias 97

def directionTable : Array ℤ := (Array.range 1025).map packedRow

theorem index_bound (a : Array ℕ) (i : ℕ) (s : ℤ) : index a i s<1025 := by
  have bound (d j : ℕ) : (2*1024*d+d+j)/(2*(d+j))<1025 := by
    by_cases h : d+j=0
    · simp [h]
    · apply (Nat.div_lt_iff_lt_mul (by omega)).2
      omega
  exact bound _ _

private theorem bounded_digit : ∀ i : Fin 1025, (digitBound (coefficients i.val) : ℤ)≤bias := by
  decide +kernel

/-- All signed Fourier numerators fit in a common radix. -/
def lookup (t : Array ℤ) (s : Array ℤ) (i j k : ℕ) : ℤ :=
  let sh := s[j]?.getD 0
  let val := getDigit radix bias (t[index edges i sh]?.getD 0) k
  if sh<0 then -((-1)^k*val) else val

theorem lookup_coefficient (s : Array ℤ) (i j : Fin 96) (k : Fin 97) :
    (lookup directionTable s i.val j.val k.val:ℚ)/denominator=coefficient s i j k := by
  let sh := s[j.val]?.getD 0
  let n := index edges i.val sh
  have hn : n<1025 := index_bound .. 
  have he : directionTable[n]?.getD 0 = packedRow n := by simp [directionTable,hn]
  have hs := fixedPackedCoefficient_correct bias (coefficients n) (coefficients_length _)
    (bounded_digit ⟨n,hn⟩) k
  change getDigit radix bias (packedRow n) k.val = _ at hs
  change ((if sh<0 then -((-1)^k.val*getDigit radix bias (directionTable[n]?.getD 0) k.val)
    else getDigit radix bias (directionTable[n]?.getD 0) k.val : ℤ):ℚ)/denominator=_
  rw [he,hs]
  by_cases h : sh<0 <;> simp only [h,↓reduceIte] <;> unfold coefficient fourierNumber <;>
    change _ = ((if decide (sh<0) then _ else _:ℤ):ℚ)/(2*(scale:ℚ)^3) <;>
    simp [h,denominator] <;> rfl

theorem abs_lookup (t : Array ℤ) (s : Array ℤ) (i j k : ℕ) : |lookup t s i j k|≤bias := by
  have hd : 0<radix := by decide +kernel
  have hb (x : ℤ) : |getDigit radix bias x k|≤bias := by
    have hz := Int.emod_nonneg (x/radix^k) hd.ne'
    have hlt := Int.emod_lt_of_pos (x/radix^k) hd
    change |x/radix^k%radix-bias|≤bias
    rw [abs_le]
    change _ < 2*bias at hlt
    omega
  unfold lookup
  dsimp only
  split
  · simpa only [abs_neg,abs_mul,abs_pow,abs_one,one_pow,one_mul] using hb _
  · exact hb _

theorem abs_coefficient (s : Array ℤ) (i j : Fin 96) (k : Fin 97) : |coefficient s i j k|≤64 := by
  rw [← lookup_coefficient,abs_div]
  have hh : |(lookup directionTable s i.val j.val k.val:ℚ)|≤(bias:ℚ) := by
    exact_mod_cast abs_lookup directionTable s i.val j.val k.val
  rw [abs_of_nonneg (show (0:ℚ)≤denominator by decide +kernel),div_le_iff₀ (by decide +kernel)]
  exact hh.trans (by decide +kernel)

end Grothendieck.Harmonic
