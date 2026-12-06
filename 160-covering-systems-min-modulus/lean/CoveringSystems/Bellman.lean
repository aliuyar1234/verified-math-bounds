import CoveringSystems.Fibre

namespace CoveringSystems.Bellman

/-- `u` is the uniform probability of a positive exponent. `positive` is a conditional mean. -/
def kernel (ρ u zero positive : Rat) : Rat := (1-ρ*u)*zero + ρ*u*positive

def joint (δ a u x y : Rat) : Rat :=
  max (Fibre.charge δ a + kernel (Fibre.goodDensity δ a) u x y)
      ((a-δ)*Fibre.cap δ + kernel (Fibre.cap δ) u x y)

def penalty (δ a : Rat) : Rat := Fibre.charge δ a - (a-δ)*Fibre.cap δ

theorem kernel_mono {ρ u x X y Y : Rat} (h : 0 ≤ ρ*u) (h' : ρ*u ≤ 1) (hx : x ≤ X) (hy : y ≤ Y) :
    kernel ρ u x y ≤ kernel ρ u X Y := by
  have hz := Rat.mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-ρ*u by grind)
  have hp := Rat.mul_le_mul_of_nonneg_left hy h
  unfold kernel; grind only

/-- A row of lower bounds can have either sign of slope as the tilt varies. -/
theorem endpoint_lower {lo ρ hi u x y : Rat} (hlo : lo ≤ ρ) (hhi : ρ ≤ hi) :
    min (kernel lo u x y) (kernel hi u x y) ≤ kernel ρ u x y := by
  by_cases h : 0 ≤ u*(y-x)
  · have hm := Rat.mul_le_mul_of_nonneg_right hlo h
    apply Rat.le_trans (b := kernel lo u x y) (by grind)
    unfold kernel; grind only
  · have hm := Rat.mul_le_mul_of_nonneg_right hhi (show 0 ≤ u*(x-y) by grind)
    apply Rat.le_trans (b := kernel hi u x y) (by grind)
    unfold kernel; grind only

/-- Exact one-step recursion for the saving over the independent full-cap scalar reference. -/
theorem difference (δ a u x y X Y : Rat) :
    Fibre.charge δ a + kernel (Fibre.cap δ) u X Y - joint δ a u x y =
      min (kernel (Fibre.goodDensity δ a) u (X-x) (Y-y) +
            (Fibre.cap δ-Fibre.goodDensity δ a)*(u*(Y-X)))
          (kernel (Fibre.cap δ) u (X-x) (Y-y) + penalty δ a) := by
  unfold joint kernel penalty
  grind

/-- The arithmetic contract for a lower-bound table at one prefix. -/
theorem lower_step {δ a u x y X Y z v l r c b t : Rat}
    (hz : z ≤ X-x) (hv : v ≤ Y-y)
    (htilt0 : 0 ≤ Fibre.goodDensity δ a*u) (htilt1 : Fibre.goodDensity δ a*u ≤ 1)
    (hfull0 : 0 ≤ Fibre.cap δ*u) (hfull1 : Fibre.cap δ*u ≤ 1)
    (hl : l ≤ Fibre.goodDensity δ a) (hr : Fibre.goodDensity δ a ≤ r)
    (hc : 0 ≤ c) (hc' : c ≤ Fibre.cap δ-Fibre.goodDensity δ a)
    (hb : 0 ≤ b) (hb' : b ≤ u*(Y-X)) (ht : t ≤ penalty δ a) :
    min (min (kernel l u z v) (kernel r u z v) + c*b) (kernel (Fibre.cap δ) u z v + t) ≤
      Fibre.charge δ a + kernel (Fibre.cap δ) u X Y - joint δ a u x y := by
  have he := endpoint_lower (u := u) (x := z) (y := v) hl hr
  have hk := kernel_mono htilt0 htilt1 hz hv
  have hf := kernel_mono hfull0 hfull1 hz hv
  have h1 := Rat.mul_le_mul_of_nonneg_right hc' hb
  have h2 := Rat.mul_le_mul_of_nonneg_left hb' (Rat.le_trans hc hc')
  rw [difference]
  grind

/-- Stop after a fixed prefix, interpolating the full comparison and the no-early-charge comparison. -/
theorem stopping {H F B C J JR t : Rat} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (cov : 1 ≤ (1-t)*H+F) (full : H+F ≤ B+C-J) (rough : F ≤ C-JR) :
    1 ≤ B+C-J-t*(B+JR-J) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left full (show 0 ≤ 1-t by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_left rough ht
  grind only

end CoveringSystems.Bellman
