import Grothendieck.BinEnclosures

open MeasureTheory

namespace Grothendieck

theorem Enclosure.plus_contains {a b : Enclosure} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.plus b).Contains (x+y) := by
  unfold Contains plus at *
  push_cast
  rw [show x+y-(a.center+b.center)= (x-(a.center:ℝ))+(y-b.center) by ring]
  exact (abs_add_le ..).trans (add_le_add hx hy)

namespace Radial

/-- All higher moments on one bin use just the two endpoint densities and the
zeroth moment. This recurrence also applies to a degenerate bin. -/
theorem moment_step (a b : ℝ) (d : ℕ) :
    2*moment a b (d+2) = a^(d+1)*Real.exp (-a^2)-b^(d+1)*Real.exp (-b^2)+(d+1)*moment a b d := by
  let f (x : ℝ) := x^(d+1)*Real.exp (-x^2)
  let df (x : ℝ) := (d+1)*(x^d*Real.exp (-x^2))-2*(x^(d+2)*Real.exp (-x^2))
  have hd (x : ℝ) : HasDerivAt f (df x) x := by
    have h := (hasDerivAt_pow (d+1) x).mul (((hasDerivAt_pow 2 x).neg).exp)
    convert! h using 1
    simp [df,pow_succ]
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (f:=f)
    (fun x _ => hd x) ((show Continuous df by unfold df; fun_prop).intervalIntegrable a b)
  unfold df at hh
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hh
  unfold f at hh
  unfold moment
  linarith

theorem moment_one (a b : ℝ) : 2*moment a b 1 = Real.exp (-a^2)-Real.exp (-b^2) := by
  have h (x : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t^2)) ((-2)*(x^1*Real.exp (-x^2))) x := by
    convert! ((hasDerivAt_pow 2 x).neg).exp using 1
    simp; ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (fun x _ => h x)
    ((show Continuous (fun x : ℝ => (-2)*(x^1*Real.exp (-x^2))) by fun_prop).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at hh
  unfold moment
  linarith

/-- The arithmetic has no transcendental inputs after supplying the three base
intervals. Each multiplication uses one rational factor. -/
def moments (a b : ℚ) (ea eb zero : Enclosure) : ℕ → Enclosure
  | 0 => zero
  | 1 => ((Enclosure.exactValue (1/2)).times ea).plus ((Enclosure.exactValue (-(1/2))).times eb)
  | d+2 =>
    (((Enclosure.exactValue (a^(d+1)/2)).times ea).plus
      ((Enclosure.exactValue (-b^(d+1)/2)).times eb)).plus
      ((Enclosure.exactValue ((d+1:ℚ)/2)).times (moments a b ea eb zero d))

theorem moments_contains (a b : ℚ) {ea eb zero : Enclosure}
    (ha : ea.Contains (Real.exp (-(a:ℝ)^2))) (hb : eb.Contains (Real.exp (-(b:ℝ)^2)))
    (hz : zero.Contains (moment a b 0)) (d : ℕ) : (moments a b ea eb zero d).Contains (moment a b d) := by
  induction d using Nat.twoStepInduction with
  | zero => exact hz
  | one =>
    have hh := Enclosure.plus_contains (Enclosure.times_contains (Enclosure.exact_contains (1/2)) ha)
      (Enclosure.times_contains (Enclosure.exact_contains (-(1/2))) hb)
    convert! hh using 1
    push_cast
    linarith [moment_one (a:ℝ) b]
  | more d ih _ =>
    have hh := Enclosure.plus_contains (Enclosure.plus_contains
      (Enclosure.times_contains (Enclosure.exact_contains (a^(d+1)/2)) ha)
      (Enclosure.times_contains (Enclosure.exact_contains (-b^(d+1)/2)) hb))
      (Enclosure.times_contains (Enclosure.exact_contains ((d+1:ℚ)/2)) ih)
    convert! hh using 1
    push_cast
    linarith [moment_step (a:ℝ) b d]

end Radial
end Grothendieck
