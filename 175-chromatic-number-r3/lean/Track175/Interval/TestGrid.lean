module

public import Track175.Interval.Guard
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Exact homogeneous interpolation coefficients and simultaneous lower
bounds. Each row covers all 27200 half-unit cells. -/
namespace Track175.Interval.Grid
open Words Exact

def D : ℤ := (95:ℕ).factorial * (2:ℤ)^95
def H : ℤ := 2^64
def norm (j : ℕ) := D * (Nat.choose 95 j:ℤ)
def loc (a i : ℕ) : ℤ := 2*((i:ℤ)-47)-a

structure Table where
  z : List (List ℤ)
  q : List ℤ
  mul : List ℤ

def at2 (t : Table) (j i : ℕ) := (t.z[j]?.getD [])[i]?.getD 0
def factor (t : Table) (i : ℕ) := t.mul[i]?.getD 0
def target (t : Table) (j : ℕ) := t.q[j]?.getD 0
def rounded (t : Table) (j i : ℕ) := H * at2 t j i / norm j
def fromList (f : ℕ → ℤ) := ((List.range 96).map f).sum

def relation (t : Table) (a i : ℕ) :=
  decide (factor t i ≠ 0 ∧ -loc a i * at2 t 0 i = factor t i * target t 0 ∧
    (1-loc a i) * at2 t 95 i = factor t i * target t 96) &&
  (List.range 95).all (fun j => decide ((1-loc a i)*at2 t j i - loc a i*at2 t (j+1) i =
    factor t i * target t (j+1)))

def rowOK (t : Table) (j : ℕ) :=
  decide (fromList (at2 t j) = norm j ∧
    fromList (fun i => |rounded t j i|) ≤ 3*H ∧ 0 < norm j)

def weights (t : Table) (j : ℕ) :=
  fromList (fun i => rounded t j i * (B:ℤ)^(95-i))

def threshold : ℤ := 1500000*H
def bias : ℤ := (B:ℤ)^95 * (threshold * unitWord 27200)

def check (x : ℤ) :=
  small 27200 150 (((x % (B:ℤ)^27295).toNat) >>> (192*95))

def lower (t : Table) (y j : ℕ) := check (weights t j * y - bias)

end Track175.Interval.Grid
