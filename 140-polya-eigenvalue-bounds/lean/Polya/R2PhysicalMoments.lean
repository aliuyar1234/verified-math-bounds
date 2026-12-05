import Polya.BernsteinIntegration
import Polya.DirichletBound
import Polya.ModalIdentity
import Polya.WeightedLinks

noncomputable section
namespace Polya
open MeasureTheory GramReplay Matrix

/-- Certified numerators for the nine finite radial programs, in hundred-millionths. -/
def r2Numerator : ℕ → ℕ
  | 2 => 72532285
  | 3 => 78224749
  | 4 => 82205650
  | 5 => 85005389
  | 6 => 87062891
  | 7 => 88640800
  | 8 => 89876011
  | 9 => 90883525
  | 10 => 91710296
  | _ => 0

namespace DirichletFourierData
variable {n k : ℕ} (d : DirichletFourierData n k)

/-- One low state has this mass under frequency measure divided by the unit ball volume. -/
def r2MassPerState : ℝ := d.κ / volume.real (Metric.ball (0 : Frequency n) 1)

/-- Spectral, transition, fourth-trace and fixed coordinates in the global program. -/
def r2GlobalEntry (p : ℕ → ℝ → ℝ) (v : Slot) : ℝ :=
  match v.group with
  | 0 => d.r2MassPerState * d.coords.m (p v.degree)
  | 1 => d.r2MassPerState * d.coords.K (fun x y => p v.degree x * p v.second y)
  | 2 => d.r2MassPerState * ((momentumSquare d.A)^2).trace.re
  | _ => 1

def r2GlobalMonomials (D : ℕ) : List ℝ :=
  (globalSlots D).map (d.r2GlobalEntry (fun a x => x^a))

def r2GlobalModes (D : ℕ) : List ℝ :=
  (globalSlots D).map (d.r2GlobalEntry (fun a x => (Legendre.mode a).eval x))

theorem r2_global_mass :
    d.r2GlobalEntry (fun a x => x^a) ⟨0,0,0,false⟩ = d.normalizedMass := by
  simp [r2GlobalEntry, Coordinates.m, r2MassPerState, normalizedMass, div_mul_eq_mul_div]

/-- At the origin, the direction is the first coordinate vector. -/
private def direction (ξ : Frequency n) (j : Fin n) : ℝ :=
  if ξ = 0 then (if j.val = 0 then 1 else 0) else ξ j / ‖ξ‖

/-- Entries before radial integration. Both bases use the same seven physical
observables and the same bin-volume coordinate. -/
def r2LocalEntry (p : ℕ → ℝ → ℝ) (v : Slot) (ξ : Frequency n) : ℝ :=
  let W := fun a => Matrix.diagonal (fun i => (p a (d.coords.x i) : ℂ))
  let a := W v.degree
  let b := W v.second
  let B := momentumSquare d.A
  let Aθ := ∑ j, (direction ξ j : ℂ) • d.A j
  let V := d.weightedMomentum 1
  let value := fun C => (fourierQuadratic C (d.z ξ)).re
  match v.group with
  | 0 => 1
  | 1 => ∑ i, p v.degree (d.coords.x i) * ‖d.z ξ i‖^2
  | 2 => value (a*Aθ*b)
  | 3 => value (a*V*b)
  | 4 => value (a*(B-V)*b)
  | 5 => value (a*Aθ^2*b)
  | 6 => value (B*Aθ*a)
  | _ => value (B^2)

/-- The three physical Bernstein bins on a half-open interval. A tail uses
inverse radius and kinetic weight. Its homogeneous tests omit the cash entry. -/
def r2BinEntry (p : ℕ → ℝ → ℝ) (inside : Bool) (l u : ℝ) (i : Fin 3) (v : Slot) : ℝ :=
  let radius := fun ξ : Frequency n => if inside then ‖ξ‖ else ‖ξ‖⁻¹
  let weight := ![Bernstein.w0 l u, Bernstein.w1 l u, Bernstein.w2 l u] i
  if !inside && v.group == 0 then 0 else
    (∫ ξ in {ξ | l ≤ radius ξ ∧ radius ξ < u},
      weight (radius ξ) * (if inside then 1 else ‖ξ‖^2) * d.r2LocalEntry p v ξ) /
        volume.real (Metric.ball (0 : Frequency n) 1)

def r2BinMonomials (D : ℕ) (inside : Bool) (l u : ℝ) (i : Fin 3) : List ℝ :=
  (localSlots D).map (d.r2BinEntry (fun a x => x^a) inside l u i)

def r2BinModes (D : ℕ) (inside : Bool) (l u : ℝ) (i : Fin 3) : List ℝ :=
  (localSlots D).map (d.r2BinEntry (fun a x => (Legendre.mode a).eval x) inside l u i)

end DirichletFourierData
end Polya
