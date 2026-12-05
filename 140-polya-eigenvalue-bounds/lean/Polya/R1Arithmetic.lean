import Mathlib.Data.Rat.Cast.Order

namespace Polya.R1
structure Trial where
  n : ℕ
  a : ℚ
  u : ℚ
  b : ℚ
  g : ℚ
  d : ℚ
deriving Repr

namespace Trial
def K (z : Trial) := 1-z.u
def A (z : Trial) := z.a-z.g
def U0 (z : Trial) := z.u-z.g*(2+4/z.n)
def U2 (z : Trial) := z.g*(1+4/z.n)-z.d
def h (z : Trial) := 2/z.n-z.b
def cutoffOK (z : Trial) (R : ℚ) : Bool :=
  let decay := z.K + min 0 z.U2 - z.h^2/(4*(z.b+max 0 z.U0))
  0 < z.n && 1 < z.a && 0 < z.b && 0 ≤ z.g && 0 < z.d && 0 < decay &&
    0 < R && z.A-min 0 z.U0 ≤ decay*R^2
end Trial

inductive Method
  | coarse (anchor : ℚ)
  | tail (anchor : ℚ)
  | polynomial (y q anchor : ℚ)
deriving Repr

/-- All input numbers are witnesses. Polynomial antiderivatives and cell
costs are recomputed by the verifier. -/
structure Cell where
  right : ℚ
  method : Method
  ticks : ℕ
deriving Repr

def moment (n i : ℕ) (l r : ℚ) : ℚ :=
  (n : ℚ) / (n+i) * (r^(n+i)-l^(n+i))

/-- Integral of the square of a sparse quartic with no cubic term. -/
def squareIntegral (n : ℕ) (l r a b c e : ℚ) : ℚ :=
  let m := fun i => moment n i l r
  a^2*m 0 + 2*a*b*m 1 + (2*a*c+b^2)*m 2 + 2*b*c*m 3 +
    (c^2+2*a*e)*m 4 + 2*b*e*m 5 + 2*c*e*m 6 + e^2*m 8

def polynomialCost (z : Trial) (l r y q anchor : ℚ) : ℚ :=
  let mid := (l+r)/2
  let c := q*y^2-(z.U0+z.U2*mid^2+2*z.d*anchor)
  let B := z.b-min 0 c
  let v0 := 2*q*y
  let v1 := -(z.h+2*q*y^2)
  let v := z.U2^2/(4*z.d)
  let c0 := z.A+z.d*anchor^2+q+max 0 c+v0^2/(4*B)+anchor*z.U2*mid^2+v*mid^4
  let c1 := -2*q*y+v0*v1/(2*B)
  let c2 := q*y^2-z.K+v1^2/(4*B)-anchor*z.U2-2*v*mid^2
  squareIntegral z.n l r c0 c1 c2 v / (4*q)

def coarseTerms (z : Trial) (l r anchor : ℚ) : ℚ × ℚ :=
  let ue := z.U0 + min (z.U2*l^2) (z.U2*r^2) + 2*z.d*anchor
  let k := z.K-z.h^2/(4*(z.b+max 0 ue))
  (ue, max 0 (z.A+z.d*anchor^2-min 0 ue-min (k*l^2) (k*r^2)))

def cellOK (z : Trial) (l : ℚ) (cell : Cell) : Bool :=
  let r := cell.right
  let v := r^z.n-l^z.n
  let lim : ℚ := cell.ticks / 10^18
  l < r && match cell.method with
  | .polynomial y q a => 0 < q && polynomialCost z l r y q a ≤ lim
  | .coarse a => (coarseTerms z l r a).2*v ≤ lim
  | .tail a =>
    let (ue,H) := coarseTerms z l r a
    1 < l && 0 < ue && H^2*v ≤ lim*(4*ue*(l-1)^2)

def checkCells (z : Trial) : ℚ → List Cell → ℚ → ℕ → Bool
  | l, [], r, ticks => l == r && ticks == 0
  | l, c::cs, r, ticks => cellOK z l c && c.ticks ≤ ticks &&
      checkCells z c.right cs r (ticks-c.ticks)

end Polya.R1
