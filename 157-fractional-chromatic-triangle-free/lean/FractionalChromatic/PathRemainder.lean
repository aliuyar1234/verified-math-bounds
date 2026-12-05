import FractionalChromatic.Kernel

namespace FractionalChromatic.Kernel

def remainder (x r t : Rat) := term (x-r) t - term x t + r*slope x t

private theorem scale3 {a A b B : Rat} (ha : 0 ≤ a) (hle : a ≤ A)
    (hb : 0 ≤ b) (hbe : b ≤ B) : a^2*b ≤ A^2*B := by
  have ha' := Rat.le_trans ha hle
  have h₁ := Rat.mul_le_mul_of_nonneg_right hle ha
  have h₂ := Rat.mul_le_mul_of_nonneg_left hle ha'
  have h₃ := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h₁ h₂) hb
  have h₄ := Rat.mul_le_mul_of_nonneg_left hbe (Rat.mul_nonneg ha' ha')
  grind

private theorem product_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a^2*b := by
  exact (show 0 < a*a*b from Rat.mul_pos (Rat.mul_pos ha ha) hb) |> fun h => by
    simpa [Rat.pow_succ] using h

/-- Comparison of nonnegative fractions by ordering the denominators. -/
private theorem divide_bound {L R a b num : Rat} (ha : 0 < a) (hb : 0 < b)
    (order : a ≤ b) (hn : 0 ≤ num) (hL : L*a = num) (hR : R*b = num) : R ≤ L := by
  have lp : 0 ≤ L := Rat.le_of_mul_le_mul_right (by simpa only [Rat.zero_mul, hL] using hn) ha
  have mul := Rat.mul_le_mul_of_nonneg_left order lp
  exact Rat.le_of_mul_le_mul_right (by rw [hR, ← hL]; exact mul) hb

theorem remainder_nonneg {x r t : Rat} (hr : 0 ≤ r) (hrx : r ≤ x)
    (ht : 0 ≤ t) (ht' : t < 1) : 0 ≤ remainder x r t := by
  have a := den_pos_inside (Rat.le_trans hr hrx) ht ht'
  have b := den_pos_inside (show 0 ≤ x-r by grind) ht ht'
  have h := remainder_identity (Rat.ne_of_gt a) (Rat.ne_of_gt b)
  have c := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1-t by grind) (Rat.mul_nonneg ht ht))
    (Rat.mul_nonneg hr hr)
  apply Rat.le_of_mul_le_mul_right (c := (den x t)^2*den (x-r) t) _ (product_pos a b)
  unfold remainder
  rw [h]; simpa [Rat.pow_succ] using c

/-- Contributions of two paths may be added even when their endpoints coincide. -/
theorem remainder_superadd {x r s t : Rat} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : r+s ≤ x) (ht : 0 ≤ t) (ht' : t < 1) :
    remainder x r t + remainder x s t ≤ remainder x (r+s) t := by
  have a := den_pos_inside (show 0 ≤ x by grind) ht ht'
  have b := den_pos_inside (show 0 ≤ x-(r+s) by grind) ht ht'
  let base := (den x t)^2 * den (x-(r+s)) t
  have pb : 0 < base := product_pos a b
  let c := (1-t)*t^2
  have cp : 0 ≤ c := by
    have := Rat.mul_nonneg (show 0 ≤ 1-t by grind) (Rat.mul_nonneg ht ht)
    unfold c; grind
  have item (v : Rat) (hv : 0 ≤ v) (hle : v ≤ r+s) :
      remainder x v t * base ≤ c*v^2 := by
    have pv := den_pos_inside (show 0 ≤ x-v by grind) ht ht'
    have ident := remainder_identity (Rat.ne_of_gt a) (Rat.ne_of_gt pv)
    have hden : den (x-(r+s)) t ≤ den (x-v) t := by
      have := Rat.mul_le_mul_of_nonneg_left hle ht
      unfold den; grind
    have hfactor := Rat.mul_le_mul_of_nonneg_left hden (Rat.mul_nonneg (Rat.le_of_lt a) (Rat.le_of_lt a))
    have hfactor' : base ≤ (den x t)^2*den (x-v) t := by unfold base; grind
    have hn := remainder_nonneg hv (show v ≤ x by grind) ht ht'
    have mul := Rat.mul_le_mul_of_nonneg_left hfactor' hn
    change remainder x v t * ((den x t)^2 * den (x-v) t) = c*v^2 at ident
    rw [ident] at mul
    exact mul
  have rr := item r hr (by grind)
  have ss := item s hs (by grind)
  have both := remainder_identity (Rat.ne_of_gt a) (Rat.ne_of_gt b)
  have cross := Rat.mul_nonneg cp (Rat.mul_nonneg hr hs)
  apply Rat.le_of_mul_le_mul_right (c := base) _ pb
  change remainder x (r+s) t * base = c*(r+s)^2 at both
  rw [Rat.add_mul, both]
  grind

/-- Each live adjacent pair supplies the unit-path curvature at degree d. -/
theorem path_lower {a b y d t : Rat} (ha : 0 < a) (ha' : a ≤ 1) (hy : 0 ≤ y)
    (hyb : y ≤ b) (hb : b ≤ d) (hb' : b-y ≤ d-1) (hd : 1 ≤ d)
    (ht : 0 ≤ t) (ht' : t < 1) :
    a*y^2 * remainder d 1 t ≤ remainder (b/a) (y/a) t := by
  have nz := Rat.ne_of_gt ha
  have eb := Rat.div_mul_cancel (a := b) nz
  have ey := Rat.div_mul_cancel (a := y) nz
  have bx : 0 ≤ b/a := Rat.le_of_mul_le_mul_right (c := a) (by rw [eb, Rat.zero_mul]; grind) ha
  have yb : y/a ≤ b/a := Rat.le_of_mul_le_mul_right (c := a) (by rw [eb, ey]; exact hyb) ha
  have P := den_pos_inside bx ht ht'
  have Q := den_pos_inside (show 0 ≤ b/a-y/a by grind) ht ht'
  have U := den_pos_inside (show 0 ≤ d by grind) ht ht'
  have V := den_pos_inside (show 0 ≤ d-1 by grind) ht ht'
  let A := den (b/a) t * a
  let B := den (b/a-y/a) t * a
  have pA : 0 < A := Rat.mul_pos P ha
  have pB : 0 < B := Rat.mul_pos Q ha
  have lowerA : A ≤ den d t := by
    have h₁ := Rat.mul_le_mul_of_nonneg_right ha' (show 0 ≤ 1-t by grind)
    have h₂ := Rat.mul_le_mul_of_nonneg_left hb ht
    have eqA : A = (1-t)*a + t*b := by unfold A den; grind only
    rw [eqA]; unfold den; grind
  have lowerB : B ≤ den (d-1) t := by
    have h₁ := Rat.mul_le_mul_of_nonneg_right ha' (show 0 ≤ 1-t by grind)
    have h₂ := Rat.mul_le_mul_of_nonneg_left hb' ht
    have eqB : B = (1-t)*a + t*(b-y) := by unfold B den; grind only
    rw [eqB]; unfold den; grind
  let c := (1-t)*t^2*a*y^2
  have cpos : 0 ≤ c := by
    have := Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (show 0 ≤ 1-t by grind) (Rat.mul_nonneg ht ht)) (Rat.le_of_lt ha))
      (Rat.mul_nonneg hy hy)
    unfold c; grind
  apply divide_bound (a := A^2*B) (b := (den d t)^2 * den (d-1) t) (num := c)
    (product_pos pA pB) (product_pos U V)
    (scale3 (Rat.le_of_lt pA) lowerA (Rat.le_of_lt pB) lowerB) cpos
  · have e := remainder_identity (Rat.ne_of_gt P) (Rat.ne_of_gt Q)
    change remainder (b/a) (y/a) t * _ = _ at e
    unfold A B c
    calc
      _ = (remainder (b/a) (y/a) t * ((den (b/a) t)^2 * den (b/a-y/a) t)) * a^3 := by grind only
      _ = _ := by rw [e]; grind
  · have e := remainder_identity (Rat.ne_of_gt U) (Rat.ne_of_gt V)
    change remainder d 1 t * _ = _ at e
    unfold c
    rw [Rat.mul_assoc, e]
    grind

end FractionalChromatic.Kernel
