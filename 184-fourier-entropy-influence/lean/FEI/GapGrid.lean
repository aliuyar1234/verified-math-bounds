module

public import FEI.ActivationCheck
public import FEI.GapTable

/-! Convex interpolation on a short grid. On each interval the budget
uses a fixed affine upper bound for each of the 1023 gap masses. -/
@[expose] public section
noncomputable section
namespace FEI.Gap
open Real Set

def pointOK (rs : List Cell) (k w e : ℕ) : Bool :=
  actCheck w e && Nat.ble (e*1000000000000 + budget k w 1 rs) 2484900000000000000000

def gridOK (rs : List Cell) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | v, e, [] => pointOK rs 0 v e
  | v, e, (w,f) :: rest => pointOK rs (v+w) v e && pointOK rs (v+w) w f &&
      gridOK rs w f rest

def grid : List (ℕ × ℕ) :=
  [(333,643044941),(450,553859800),(600,471671900),(1000,339798893),
   (1600,240397469),(2400,173278328),(3300,131961273),(4400,102218639),
   (5600,82059246),(7200,64980776),(9500,50020855),(11000,43491970)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem grid_valid : gridOK table 0 1386294362 grid = true := by decide +kernel

end FEI.Gap
