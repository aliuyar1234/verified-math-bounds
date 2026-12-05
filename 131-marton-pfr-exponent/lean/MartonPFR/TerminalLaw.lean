import MartonPFR.KLSymmetrization
import MartonPFR.ConditionalRows
import MartonPFR.Terminal

open Convexity
open scoped Classical

namespace MartonPFR

inductive KLCoordinate where
  | objective
  | distance
  | centered (width : Nat) (rows : Array Nat)
  | projection (width : Nat) (base : Array Nat) (output : Nat)
  deriving DecidableEq

noncomputable def KLCoordinate.value {G : Type} [Fintype G] [AddCommGroup G]
    (P : StdSimplex ℝ G) : KLCoordinate → ℝ
  | .objective => optimum P
  | .distance => ruzsaDistance P P
  | .centered n w => BinaryRows.entropyOf (powerLaw n P) w - w.size * entropy P
  | .projection n w v => BinaryRows.flagCost (klProjection P) (powerLaw n P) w v

def KLCoordinate.alwaysNonnegative : KLCoordinate → Bool
  | .projection .. | .distance => true
  | _ => false

theorem KLCoordinate.nonnegative {G : Type} [Fintype G] [AddCommGroup G] (P : StdSimplex ℝ G)
    (k : KLCoordinate) (hk : k.alwaysNonnegative = true) : 0 ≤ k.value P := by
  cases k with
  | objective | centered => contradiction
  | distance => exact ruzsaDistance_nonneg _ _
  | projection n w v =>
    exact Finset.sum_nonneg fun i _ => mul_nonneg (StdSimplex.weights_nonneg _) (klProjection_nonneg _ _)

end MartonPFR
