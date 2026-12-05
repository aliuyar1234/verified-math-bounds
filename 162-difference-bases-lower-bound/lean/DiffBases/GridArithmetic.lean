import DiffBases.KernelGrid
import DiffBases.KernelInterpolation

namespace DiffBases.KernelGrid

structure Mode where
  frequency : ℚ
  c : ℤ
  s : ℤ
  amplitudeBound : ℚ
  step : Pair

def Mode.term (v : Mode) : KernelTerm := ⟨v.frequency,v.c,v.s,v.amplitudeBound⟩
def Mode.weight (v : Mode) := |v.c|+|v.s|

abbrev State := List (Mode × Pair)
def states (Q : ℤ) (modes : List Mode) (n : ℕ) : State :=
  modes.map fun v ↦ (v,row Q v.step n)

def advance (Q : ℤ) (rs : State) : State := rs.map fun (v,z) ↦ (v,rotate Q v.step z)
def sumAt (neg : Bool) (rs : State) : ℤ :=
  (rs.map fun (v,z) ↦ v.c*z.x+v.s*(if neg then -z.y else z.y)).sum

def node (Q zero l r lo : ℤ) (n : ℕ) (rs : State) : Bool :=
  (!(decide (l ≤ (n:ℤ) ∧ (n:ℤ) ≤ r)) || decide (lo ≤ zero*Q+sumAt false rs)) &&
  (!(decide (l ≤ -(n:ℤ) ∧ -(n:ℤ) ≤ r)) || decide (lo ≤ zero*Q+sumAt true rs))

def visits (Q zero l r lo : ℤ) (n : ℕ) (rs : State) : ℕ → Bool
  | 0 => node Q zero l r lo n rs
  | h+1 => node Q zero l r lo n rs && visits Q zero l r lo (n+1) (advance Q rs) h

def gridCheck (Q zero l r lo : ℤ) (modes : List Mode) (N : ℕ) : Bool :=
  visits Q zero l r lo 0 (states Q modes 0) N

structure Polynomial where
  grid : ℤ
  precision : ℤ
  zero : ℤ
  modes : List Mode
  shift : ℚ
  normalization : ℚ

structure IntervalCheck where
  left : ℤ
  right : ℤ
  lowest : ℤ
  level : ℚ

def IntervalCheck.extent (t : IntervalCheck) := max t.left.natAbs t.right.natAbs

def IntervalCheck.passes (t : IntervalCheck) (p : Polynomial) : Bool :=
  gridCheck p.precision p.zero t.left t.right t.lowest p.modes t.extent

end DiffBases.KernelGrid
