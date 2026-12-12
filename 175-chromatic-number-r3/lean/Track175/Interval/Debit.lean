module

public import Track175.Interval.DegreeValue

@[expose] public section

namespace Track175.Interval.Exact
open ScalarBook Record Bessel
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def known (r : ℕ) := 2 ≤ rate r ∧ rate r < m ∧ radius (rate r) = r

def useful : Atom → Bool
  | .scalar _ => false
  | .pair l r s => decide (l ≤ 134) && decide (2 ≤ rate r ∧ rate r < m ∧ radius (rate r) = r) &&
      decide (2 ≤ rate s ∧ rate s < m ∧ radius (rate s) = s)
  | .mixed l r => decide (l ≤ 134) && decide (2 ≤ rate r ∧ rate r < m ∧ radius (rate r) = r)
  | .square l => decide (l ≤ 134)

def charged : Atom → ℕ
  | .scalar _ => 0
  | .pair _ _ _ => 6
  | .mixed _ _ => 30006
  | .square _ => 150000

def priced (q : Term) := q.2.natAbs * charged q.1
def approved (q : Term) := useful q.1

theorem approved_all : shellChunks.all (fun bs => bs.all (fun b => b.all approved)) = true := by
  decide +kernel

theorem price_all : addUp (addUp (addUp priced)) shellChunks ≤ 300000000000000000 := by
  decide +kernel

end Track175.Interval.Exact
