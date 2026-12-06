import Std

namespace CoveringSystems.Tail

/-- The factor converting the upper prime-stage charge to third-moment units. -/
def chargeScale : Rat := 27 * 14^2 * 139 / 320

theorem reserve_step {j M N R L : Rat} (hj : 0 ≤ j) (hR : 0 ≤ R)
    (hM : M ≤ R * j^2)
    (growth : 140 * (j+1) * N ≤ (140 * (j+1) + 141) * M)
    (loss : 140 * (j+1)^3 * L ≤ 139 * M) : N ≤ (R-L) * (j+1)^2 := by
  have hpos : 0 < 140 * (j+1) := by grind
  have ha := Rat.mul_le_mul_of_nonneg_left hM (show 0 ≤ 140 * (j+3) by grind)
  have hb := Rat.mul_le_mul_of_nonneg_left (show (j+3)*j^2 ≤ (j+1)^3 by grind) hR
  apply Rat.le_of_mul_le_mul_left (c := 140 * (j+1)) _ hpos
  grind

def chargeSum (charge : Nat → Rat) (j : Nat) : Nat → Rat
  | 0 => 0
  | n+1 => charge (j+1) + chargeSum charge (j+1) n

/-- A finite-period form of the infinite-tail estimate, obtained by telescoping.
`M j` bounds the third moment after `j` primes. The constant is the one in R4. -/
theorem finite_tail {M cost : Nat → Rat} {start : Nat}
    (hm : ∀ j, 0 ≤ M j)
    (hg : ∀ j, start ≤ j → 140 * ((j : Rat)+1) * M (j+1) ≤
      (140 * ((j : Rat)+1) + 141) * M j)
    (hc : ∀ j, start ≤ j → 27 * 14^3 * ((j : Rat)+1)^3 * cost (j+1) ≤ 32 * M j)
    {R : Rat} (hR : 0 ≤ R) (hM : M start ≤ R * (start : Rat)^2) (n : Nat) :
    chargeScale * chargeSum cost start n ≤ R := by
  suffices hh : ∀ n j (r : Rat), start ≤ j → 0 ≤ r → M j ≤ r * (j : Rat)^2 →
      chargeScale * chargeSum cost j n ≤ r from hh n start R (Nat.le_refl _) hR hM
  intro len
  induction len with
  | zero => intro j r _ hr _; simp [chargeSum, Rat.mul_zero]; exact hr
  | succ k ih =>
    intro j r hs hr hmj
    let L := chargeScale * cost (j+1)
    have he : 140 * ((j : Rat)+1)^3 * L ≤ 139 * M j := by
      have := hc j hs
      dsimp [L, chargeScale]
      grind
    have hn := reserve_step (Rat.natCast_nonneg (a := j)) hr hmj (hg j hs) he
    have hpos : 0 < ((j : Rat)+1)^2 := Rat.pow_pos (by have := Rat.natCast_nonneg (a := j); grind)
    have hnext : 0 ≤ r-L := by
      apply Rat.le_of_mul_le_mul_right (c := ((j : Rat)+1)^2) _ hpos
      have := hm (j+1)
      grind
    have := ih (j+1) (r-L) (by omega) hnext (by simpa using hn)
    simp only [chargeSum]
    dsimp [L] at *
    grind

/-- The sharp cubic bound for the positive part of `y-x` after clearing divisions. -/
theorem cubic_hinge {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    27 * x^2 * (if x < y then y-x else 0) ≤ 4*y^3 := by
  split
  · have hs : 0 ≤ (2*y-3*x)^2 := by
      by_cases h : 0 ≤ 2*y-3*x
      · exact Rat.pow_nonneg h
      · have : 0 ≤ (3*x-2*y)^2 := Rat.pow_nonneg (by grind)
        grind
    have := Rat.mul_nonneg hs (show 0 ≤ y+3*x by grind)
    grind
  · have := Rat.pow_nonneg (n := 3) hy
    grind

end CoveringSystems.Tail
