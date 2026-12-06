import CoveringSystems.Exponent
import CoveringSystems.Tail
import CoveringSystems.PrimeIndex

namespace CoveringSystems.Moment

/-- Cubic moment of `x` plus a geometric number of further digits, written in terms of its mean `v`. -/
def cubic (v x : Rat) : Rat := x^3 + 3*x^2*v + 3*x*(v+2*v^2) + v+6*v^2+6*v^3

private theorem cubic_ge {x v : Rat} (hx : 0 ≤ x) (hv : 0 ≤ v) : x^3 ≤ cubic v x := by
  have h2 := Rat.pow_nonneg (n := 2) hv
  have h3 := Rat.pow_nonneg (n := 3) hv
  have h4 := Rat.mul_nonneg (Rat.pow_nonneg (n := 2) hx) hv
  have h5 := Rat.mul_nonneg hx (show 0 ≤ v+2*v^2 by grind)
  unfold cubic; grind only

private theorem cubic_step {u v : Rat} (h : (1-u)*v=u) (x : Rat) :
    (1-u)*x^3 + u*cubic v (x+1) = cubic v x := by unfold cubic; grind only

private theorem weighted_map (μ : List (Nat × Rat)) (f : Nat → Rat) (u : Rat) :
    mass (μ.map (fun (v,w) => (v+1,u*w))) f = u*mass μ (fun v => f (v+1)) := by
  induction μ with
  | nil => simp [mass]
  | cons z zs ih => simp only [List.map_cons, mass, ih]; grind only

private theorem positive_cubic {u v : Rat} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : (1-u)*v=u)
    (n : Nat) (x : Rat) (hx : 0 ≤ x) :
    mass (Exponent.positiveLaw u n) (fun t => (x+(t : Rat))^3) ≤ cubic v (x+1) := by
  induction n generalizing x with
  | zero => simpa [Exponent.positiveLaw, mass, Rat.add_zero] using cubic_ge (x := x+1) (by grind) hv
  | succ n ih =>
    rw [Exponent.positiveLaw, mass, weighted_map]
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    rw [mass_congr (Exponent.positiveLaw u n) (f := fun t => (x+((t : Rat)+1))^3)
      (g := fun t => (x+1+(t : Rat))^3) (fun t => by grind only)]
    have h := Rat.mul_le_mul_of_nonneg_left (ih (x+1) (by grind)) hu
    have H := cubic_step he (x+1)
    grind only

/-- Uniform in the finite exponent cutoff. The same polynomial majorizes every finite period. -/
theorem exponent_third_moment {u v ρ : Rat} (hu : 0 ≤ u) (hv : 0 ≤ v) (hρ : 0 ≤ ρ)
    (he : (1-u)*v=u) (n : Nat) : mass (Exponent.law u ρ n) (fun t => (1+(t : Rat))^3) ≤
      1+ρ*(7*v+12*v^2+6*v^3) := by
  rw [Exponent.law_mean]
  have h := Rat.mul_le_mul_of_nonneg_left (positive_cubic hu hv he n 1 (by decide)) (Rat.mul_nonneg hρ hu)
  have eq : 1-ρ*u+ρ*u*cubic v (1+1) = 1+ρ*(7*v+12*v^2+6*v^3) := by unfold cubic; grind only
  simp; grind only

/-- The factor 14.1 from R4 follows already when the prime minus one exceeds 1000. -/
theorem large_prime_growth {t v ρ : Rat} (ht : 1000 ≤ t) (hv : 0 ≤ v) (htv : t*v=1)
    (hc : ρ ≤ 2) : 10*t*(1+ρ*(7*v+12*v^2+6*v^3)) ≤ 10*t+141 := by
  have htpos : 0 < t := by grind
  have hsmall : v ≤ 1/1000 := by
    have h := Rat.mul_le_mul_of_nonneg_right ht hv
    grind only
  have h1 := Rat.mul_le_mul_of_nonneg_right hsmall hv
  have h2 := Rat.pow_nonneg (n := 2) hv
  have h3 := Rat.pow_nonneg (n := 3) hv
  have hr := Rat.mul_le_mul_of_nonneg_right hc (show 0 ≤ 7*v+12*v^2+6*v^3 by grind)
  have H := Rat.mul_le_mul_of_nonneg_left hr (Rat.le_of_lt htpos)
  have H1 := congrArg (· * v) htv
  have H2 := congrArg (· * v^2) htv
  grind only

end CoveringSystems.Moment
