import Init

/-! Exact integer certificate for the knots, joins and endpoint tests of the quadratic cells. -/

namespace SpencerDiscrepancy.Cells

structure Parameters where
  scale : Int
  budget : Int
  cap : Int
  tailStart : Int

structure Knot where
  x : Int
  value : Int
  slope : Int
  deriving DecidableEq

structure Step where
  curvature : Int
  stop : Knot

/-- All four quantities use one common denominator. The test applies at both ends of a cell. -/
def endpoint (p : Parameters) (k : Knot) (g : Int) : Bool :=
  let s := p.scale
  let b := 2*k.x*k.slope - k.value*s
  let a := k.x*s*g
  let l := (p.tailStart-s)*b*g - p.budget*k.x*s*g - p.tailStart*s^3
  let c := p.budget*s^4
  let q := fun y => a*y^2 + l*y + c
  decide (0 < k.x) && decide (0 < k.slope) &&
    decide (s^2 ≤ p.budget*g) && decide (s^3 ≤ b*g) && decide (s^3 ≤ p.cap*k.x*g) &&
    ((decide (0 ≤ 2*a*p.budget+l) && decide (0 ≤ q p.budget)) ||
     (decide (2*a*p.cap+l ≤ 0) && decide (0 ≤ q p.cap)) ||
     decide (l^2 ≤ 4*a*c))

def stepOK (p : Parameters) (start : Knot) (step : Step) : Bool :=
  let stop := step.stop
  let g := step.curvature
  let s := p.scale
  let h := stop.x - start.x
  decide (0 < h) && decide (0 < g) &&
    decide ((stop.slope-start.slope)*s = -g*h) &&
    decide ((stop.value-start.value)*2*s^2 = 2*start.slope*h*s - g*h^2) &&
    endpoint p start g && endpoint p stop g

def checkChain (p : Parameters) (start last : Knot) : List Step → Bool
  | [] => decide (start = last)
  | step :: steps => stepOK p start step && checkChain p step.stop last steps

inductive Chain (p : Parameters) : Knot → Knot → List Step → Prop where
  | nil (start : Knot) : Chain p start start []
  | cons {start last : Knot} {step : Step} {tail : List Step} :
      stepOK p start step = true → Chain p step.stop last tail → Chain p start last (step :: tail)

theorem checkChain_sound {p : Parameters} {start last : Knot} {steps : List Step}
    (h : checkChain p start last steps = true) : Chain p start last steps := by
  induction steps generalizing start with
  | nil =>
    simp [checkChain] at h
    subst last
    exact .nil _
  | cons step steps ih =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    exact .cons hl (ih hr)

theorem Chain.append {p : Parameters} {a b c : Knot} {left right : List Step}
    (hl : Chain p a b left) (hr : Chain p b c right) : Chain p a c (left ++ right) := by
  induction hl with
  | nil => exact hr
  | cons h _ ih => exact .cons h (ih hr)

end SpencerDiscrepancy.Cells
