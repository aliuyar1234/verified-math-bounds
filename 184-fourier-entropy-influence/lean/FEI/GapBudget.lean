module

public import FEI.GapJump

/-! A backward recurrence for the largest cost at any stopping position.
On each interval use the same choice of cap or slope at both ends.
Mass bounds have twelve decimal places, logarithms have nine. -/
@[expose] public section
noncomputable section
namespace FEI.Gap
open Finset Real

structure Cell where
  ceiling : ℕ
  intercept : ℕ
  slope : ℕ
  jump : ℕ

def Valid (d : ℕ) (r : Cell) : Prop :=
  cap d ≤ (r.ceiling:ℝ)/1000000000 ∧
  1/(2:ℝ)^d ≤ (r.intercept:ℝ)/1000000000 ∧
  SlopeOK d ((r.slope:ℝ)/1000000000) ∧
  gapJump d ≤ (r.jump:ℝ)/1000000000

def ValidFrom : ℕ → List Cell → Prop
  | d, [] => d = 1024
  | d, r :: rs => Valid d r ∧ ValidFrom (d+1) rs

def line (r : Cell) (k : ℕ) : Bool :=
  k != 0 && 2000 * r.intercept + r.slope * k ≤ 2000 * r.ceiling

def mass (r : Cell) (k w : ℕ) : ℕ :=
  if line r k then 1000 * r.intercept + r.slope * w else 1000 * r.ceiling

/-- Zero as selector k is reserved for the final half-line. The terminal
cost is 3/40, using the central mass of level 1023. -/
def budget (k w : ℕ) : ℕ → List Cell → ℕ
  | _, [] => 75000000000000000000
  | d, r :: rs =>
    let z := mass r k w
    r.jump*z + max (if d = 1 then 0 else 1098612289*z) (budget k w (d+1) rs)

def prefixSum (u : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, gapJump (j+1)*u (j+1)

def mix (a b : ℝ) (v w : ℕ) := a * (v:ℝ) + b * (w:ℝ)
