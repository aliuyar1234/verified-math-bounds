import Std

namespace FractionalChromatic.Kernel

def den (x t : Rat) := 1 - t + t*x
def term (x t : Rat) := (1-t) / den x t
def slope (x t : Rat) := -(1-t)*t / (den x t)^2
def A (x t : Rat) := t*(1+x-t) / den x t
def K (x t : Rat) := (1-t)*((1+x)*(1-t)+2*x*t) / (den x t)^2

theorem den_pos {x t : Rat} (hx : 0 < x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < den x t := by
  by_cases h : t = 0
  · subst t; unfold den; grind
  · have := Rat.mul_pos (show 0 < t by grind) hx
    unfold den
    grind

theorem den_pos_inside {x t : Rat} (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t < 1) :
    0 < den x t := by
  have := Rat.mul_nonneg ht hx
  unfold den
  grind

/-- Exact error of the right-endpoint rule on one interval. -/
theorem endpoint_identity {x a b : Rat} (ha : den x a ≠ 0) (hb : den x b ≠ 0) :
    (A x b - A x a - (b-a)*K x b) * (den x a * (den x b)^2) =
      (b-a)^2 * x^2 := by
  have h₁ := Rat.div_mul_cancel (a := b*(1+x-b)) hb
  have h₂ := Rat.div_mul_cancel (a := a*(1+x-a)) ha
  have hb₂ : (den x b)^2 ≠ 0 := by
    grind
  have h₃ := Rat.div_mul_cancel (a := (1-b)*((1+x)*(1-b)+2*x*b)) hb₂
  unfold A K den at *
  grind

theorem endpoint_lower {x a b : Rat} (hx : 0 < x) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    (b-a)*K x b ≤ A x b - A x a := by
  have pa := den_pos hx ha (Rat.le_trans hab hb)
  have pb := den_pos hx (Rat.le_trans ha hab) hb
  have pp := Rat.mul_pos pa (Rat.mul_pos pb pb)
  have h := endpoint_identity (Rat.ne_of_gt pa) (Rat.ne_of_gt pb)
  have pos := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b-a by grind))
    (Rat.mul_nonneg (Rat.le_of_lt hx) (Rat.le_of_lt hx))
  have hh : 0 ≤ (A x b - A x a - (b-a)*K x b) * (den x a * (den x b)^2) := by grind
  have positive : 0 < den x a * (den x b)^2 := by grind
  have hnon := Rat.le_of_mul_le_mul_right (a := 0) (b := A x b - A x a - (b-a)*K x b)
    (by simpa using hh) positive
  grind

theorem term_ode {x t : Rat} (h : den x t ≠ 0) :
    (1+x)*term x t + x*(x-1)*slope x t = K x t := by
  have h₂ : (den x t)^2 ≠ 0 := by
    grind
  have ha := Rat.div_mul_cancel (a := 1-t) h
  have hb := Rat.div_mul_cancel (a := -(1-t)*t) h₂
  have hc := Rat.div_mul_cancel (a := (1-t)*((1+x)*(1-t)+2*x*t)) h₂
  unfold term slope K den at *
  grind

/-- Clearing the three positive denominator factors gives a square. -/
theorem remainder_identity {x r t : Rat} (h : den x t ≠ 0) (h' : den (x-r) t ≠ 0) :
    (term (x-r) t - term x t + r*slope x t) * ((den x t)^2 * den (x-r) t) =
      (1-t)*t^2*r^2 := by
  have h₂ : (den x t)^2 ≠ 0 := by
    grind
  have ha := Rat.div_mul_cancel (a := 1-t) h'
  have hb := Rat.div_mul_cancel (a := 1-t) h
  have hc := Rat.div_mul_cancel (a := -(1-t)*t) h₂
  unfold term slope den at *
  grind

end FractionalChromatic.Kernel
