import Init
namespace Reed
open Std Lean.Grind
section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The two branches in (3) imply the supporting affine line (4). -/
theorem legendreMatching (x e w v y : K) (hv : 0 ≤ v) (hy : 0 ≤ y)
    (h : 2*e+w ≤ x → (x-2*e)^2-w^2 ≤ 2*y) :
    v*x-(2*e*v+(v^2+w^2)/2) ≤ y := by
  by_cases hx : 2*e+w ≤ x
  · have := h hx
    have := OrderedRing.sq_nonneg (a := x-2*e-v)
    grind
  · have := OrderedRing.sq_nonneg (a := v-w)
    have := OrderedRing.mul_nonneg hv (show 0 ≤ 2*e+w-x by grind)
    grind

/-- Legendre bound (H4) for all sizes, including the zero-density branch. -/
theorem legendreHarmonic (x e w v y : K) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hv : 0 ≤ v) (hy : 0 ≤ y)
    (h : 2*e < x → (x-2*e)^2/2 + 2*(e-w)*(x-2*e)/3-e*w ≤ y) :
    v*x-(2*e*v+e*w+(v-2*(e-w)/3)^2/2) ≤ y := by
  by_cases hx : 2*e < x
  · have := h hx
    have := OrderedRing.sq_nonneg (a := x-2*e-v+2*(e-w)/3)
    grind
  · have := OrderedRing.mul_nonneg he hw
    have := OrderedRing.mul_nonneg hv (show 0 ≤ 2*e-x by grind)
    have := OrderedRing.sq_nonneg (a := v-2*(e-w)/3)
    grind

/-- r is the nonnegative square root of the matching density. -/
theorem lowAlpha (a r : K) (ha : 0 < a) (ha' : a ≤ 3/5) (_hr : 0 ≤ r)
    (hs : r^2 = a*(1-2*(41/250))*(1-(1/2+41/250)*a)) :
    (41/250+1/1000)*a < r^2*(1/2-r/6) := by
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ 3/5-a by grind)
    (show 0 ≤ 1-(1/2+41/250)*(3/5+a) by grind)
  have hr' : r ≤ 1/2 := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (show 0 < r-1/2 by grind) (show 0 < r+1/2 by grind)
    grind
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ 3/5-a by grind)
  have h₃ := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := r))
    (show 0 ≤ 1/2-r by grind)
  grind

/-- Exact, readable endpoint bound using sqrt(94752/390625) ≤ 1/2. -/
theorem lowAlphaEndpoint (r : K) (_hr : 0 ≤ r) (hs : r^2 = 94752/390625) :
    (41/250+1/1000 : K) < 2632/15625 ∧
    2632/15625 ≤ (94752/390625)*(1/2-r/6)/(3/5) := by
  have hh : r ≤ 1/2 := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (show 0 < r-1/2 by grind) (show 0 < r+1/2 by grind)
    grind
  grind

theorem overlapRange (r : K) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ r-r^2 ∧ r-r^2 ≤ 1/4 := by
  have := OrderedRing.sq_nonneg (a := r-1/2)
  have := OrderedRing.mul_nonneg hr (show 0 ≤ 1-r by grind)
  grind

/-- Cleared derivative bound for v²/(2-v). The denominator is positive on the domain. -/
theorem derivativeRatio (v : K) (hv : 0 ≤ v) (hv' : v ≤ 1/4) :
    0 < 2-v ∧ 0 ≤ 4*v-v^2 ∧ 49*(4*v-v^2) ≤ 15*(2-v)^2 := by
  have := OrderedRing.mul_nonneg hv (show 0 ≤ 4-v by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ 1/4-v by grind) (show 0 ≤ 15/4-v by grind)
  grind

theorem derivativeBounds (r : K) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    1/4 ≤ 1/2-r/4 ∧ -(1/2) ≤ r/2-r^2 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-r by grind) (show 0 ≤ r+1/2 by grind)
  grind
end

theorem continuousEndpoint : (1/3+1/30+1/840 : Rat) = 103/280 := by decide +kernel
theorem derivativeMargin : (15/49 : Rat) < 1 ∧ (15/(12*49) : Rat) < 1/4 := by decide +kernel

def scheduleCost (n T : Nat) : Rat := 2/(n-1 : Rat)+1/(2^(T/n) : Rat)
theorem hardSchedule : scheduleCost (10^8) (30*10^8) < 1/10^6 := by decide +kernel
theorem middleSchedule : scheduleCost (10^14) (50*10^14) < 1/10^12 := by decide +kernel

/-- Pascal recursion, with no division and with out-of-range values zero. -/
def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binomial n k + binomial n (k+1)

def bonferroni7 (n : Nat) : Int :=
  1 - binomial n 1 + binomial n 2 - binomial n 3 +
    binomial n 4 - binomial n 5 + binomial n 6 - binomial n 7

theorem seventhBonferroni (n : Nat) : bonferroni7 n ≤ (if n = 0 then 1 else 0) := by
  cases n with
  | zero => decide
  | succ n =>
    simp [bonferroni7, binomial, Int.natCast_add]
    omega

end Reed
