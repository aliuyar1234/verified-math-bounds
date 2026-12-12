module

public import Track175.Trig

@[expose] public section

/-! A proof-producing interval check for the two line inequalities.
The argument represented by k is k / 131072. The radius is in the same units. -/
namespace Track175.Grid
open Trig

def sample (k : ℤ) : ℤ :=
  840 * sine (8*k) + 672 * sine k + 416 * sine (2*k) - 146 * sine (4*k)

def pass (k d : ℤ) : Bool :=
  decide (0 ≤ k ∧ k ≤ 6291456 ∧
    1146*d*scale + 512*scale ≤ 45*k*scale + 131072*sample k)

def cover : ℕ → ℤ → ℤ → Bool
  | 0, k, d => pass k d
  | n+1, k, d => pass k d ||
      (cover n (k-d/2) (d/2) && cover n (k+d/2) (d/2))

end Track175.Grid
