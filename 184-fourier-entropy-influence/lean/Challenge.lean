module

public import FEI

/-! Statement inventory. Each target is a proposition. See Solution for
the proved results and the precise hypotheses of the reductions. -/
@[expose] public section
noncomputable section
namespace FEI.Claims

def weightedProduct : Prop := Single (@Threshold) (35/4)

def weightedTree : Prop :=
  ∀ {a : Cube} {f : Fn a}, ReadOnceGates (@Threshold) f →
    ∀ q : Law a, Hplus q f ≤ 35/4 * (D q f - V q f)

def ordinaryFair : Prop :=
  ∀ {a : Cube} {f : Fn a}, Threshold f →
    H f ≤ fairConstant * I f ∧ (0 < I f → H f < 4.88 * I f)

def transfer : Prop :=
  ∀ {a : Cube} {f : Fn a} {C : ℝ}, Boolean f → FairRestrictions C f →
    ∀ q : Law a, Hplus q f ≤ (max C (15/2) + 17/8) * (D q f - V q f)

def unbounded (G : GateClass) : Prop :=
  ∀ C : ℝ, ∃ (a : Cube) (f : Fn a), G f ∧ 0 < I f ∧ C * I f < M f

def endpoints : Prop :=
  unbounded (@Tree) ∧ unbounded (@PositiveThreshold) ∧ unbounded (@TwoBranches)

end FEI.Claims
