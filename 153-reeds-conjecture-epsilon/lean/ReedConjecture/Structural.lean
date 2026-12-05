import ReedConjecture.Critical
import ReedConjecture.Analysis
namespace Reed.Structural
open Std Lean.Grind

/-- Equation (3), before division by D². The unmatched vertices give h−2m ≤ W. -/
theorem density_from_matching (h m W E edges : Nat)
    (matchesFit : 2*m ≤ h) (unmatched : h-2*m ≤ W) (large : 2*E+W ≤ h)
    (count : Stopping.target h m E ≤ edges) :
    ((h:Int)-2*E)^2-(W:Int)^2 ≤ 4*edges := by
  have a : E ≤ m := by omega
  have b : m+E ≤ h := by omega
  have sub1 : ((m-E:Nat):Int) = (m:Int)-E := by omega
  have sub2 : ((h-m-E:Nat):Int) = (h:Int)-m-E := by omega
  have hcount : ((Stopping.target h m E:Int)) ≤ (edges:Int) := by omega
  simp only [Stopping.target,Int.natCast_mul,sub1,sub2] at hcount
  have diff : 0 ≤ (W:Int)-((h:Int)-2*m) := by omega
  have sum : 0 ≤ (W:Int)+((h:Int)-2*m) := by omega
  have := Int.mul_nonneg diff sum
  grind

section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Chord bound on the reciprocal, in denominator-cleared form. -/
theorem harmonic_chord (H d t : K) (ht : 0 ≤ t) (hd : t ≤ d) :
    H*(H-d) ≤ (H-t)*(H-d+t) := by
  have := OrderedRing.mul_nonneg ht (show 0 ≤ d-t by grind)
  grind

/-- Rearrangement of the chord estimate leading to H2. Includes H₀ ≤ d. -/
theorem harmonic_degree (x e w d y : K) (h : 2*e < x) (he : 0 ≤ e)
    (hw : 0 ≤ w) (hy : 0 ≤ y)
    (chord : d < x-e → 2*(x-e)*(x-e-d) ≤ x*(x-e-d)+y+w*(x-e)) :
    (x-2*e)*(x-e-d) ≤ y+w*(x-e) := by
  by_cases hd : d < x-e
  · have := chord hd; grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ x-2*e by grind) (show 0 ≤ d-(x-e) by grind)
    have := OrderedRing.mul_nonneg hw (show 0 ≤ x-e by grind)
    grind

theorem weighted_cauchy (a b x y : K) :
    a*b*(x+y)^2 ≤ (a+b)*(a*x^2+b*y^2) := by
  have := OrderedRing.sq_nonneg (a := a*x-b*y)
  grind

def residual (e beta t : K) := e*t-beta*t^2/2

/-- The three branches of the stopping credit max_{0≤t≤1}(e t−β t²/2). -/
theorem credit_optimum (e β t : K) (he : 0 ≤ e) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (β ≤ e → residual e β t ≤ residual e β 1) ∧
    (e < β → residual e β t ≤ residual e β (e/β)) := by
  constructor
  · intro h
    have := OrderedRing.mul_nonneg (show 0 ≤ e-β by grind) (show 0 ≤ 1+t by grind)
    have := OrderedRing.mul_nonneg he (show 0 ≤ 1-t by grind)
    have hh : 0 ≤ 2*e-β*(1+t) := by grind
    have := OrderedRing.mul_nonneg hh (show 0 ≤ 1-t by grind)
    unfold residual; grind
  · intro h
    have id := Field.div_mul_cancel (x := e) (show β ≠ 0 by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ β by grind) (OrderedRing.sq_nonneg (a := t-e/β))
    unfold residual
    have eq : e*t = (e/β*β)*t := by rw [id]
    have eq' : e*(e/β) = (e/β*β)*(e/β) := by rw [id]
    grind

/-- Convexity check needed when (4) is charged at the larger of its two endpoint costs. -/
theorem matching_interval_cost (z v lo hi a p : K) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (mix : a = (1-p)*lo+p*hi) :
    2*z*a*v+(v^2+(1-a)^2)/2 ≤
      (1-p)*(2*z*lo*v+(v^2+(1-lo)^2)/2)+p*(2*z*hi*v+(v^2+(1-hi)^2)/2) := by
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hp (show 0 ≤ 1-p by grind))
    (OrderedRing.sq_nonneg (a := hi-lo))
  subst a
  grind
end
end Reed.Structural
