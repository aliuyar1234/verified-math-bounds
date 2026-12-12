module

public import Track175.Residual.Test

@[expose] public section

namespace Track175.Words

structure Link where
  d : ℕ
  w : ℤ
  cap : ℕ

def num (r s : ℕ) (q : Link) : ℤ := (r:ℤ)^2 + (s:ℤ)^2 - (q.d:ℤ)^2
def den (r s : ℕ) : ℤ := 2*(r:ℤ)*s

def energyCheck (a b : ℤ) (y t : ℕ) : Bool :=
  let u := center y 16383
  let v := center y 16384
  decide (0 < t ∧
    100 * ((u*u+v*v)*b - 2*a*u*v)*b ≤
    99 * ((t:ℤ)*2^64)^2 * (b*b - a*a))

def arcCheck (a b : ℤ) (y t : ℕ) : Bool :=
  decide (0 < b ∧ b ≤ 4500000 ∧ |a| ≤ b) &&
    (if |a| = b then y == 0 else test a b y && energyCheck a b y t)

def verify (r s : ℕ) : List Link → List ℕ → Bool
  | [], [] => true
  | q :: qs, y :: ys =>
    arcCheck (num r s q) (den r s) y q.cap && verify r s qs ys
  | _, _ => false

def combine : List Link → List ℕ → ℤ
  | q :: qs, y :: ys =>
    (if y = 0 then 0 else q.w * poly y) + combine qs ys
  | _, _ => 0

def Certified (r s : ℕ) (qs : List Link) (z : ℤ) : Prop :=
  ∃ ys : List ℕ, verify r s qs ys = true ∧ combine qs ys = z

end Track175.Words
