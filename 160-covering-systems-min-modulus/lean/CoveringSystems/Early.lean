import Std

namespace CoveringSystems.Early

/-- The distortion numerator has denominator 10000. -/
abbrev Stage := Nat × Nat

def schedule : List Stage :=
  [(2,1), (3,1), (5,2), (7,5), (11,11), (13,16), (17,46), (19,44), (23,62)]

structure Atom where
  n : Nat
  dividesWeight : Nat
  pointWeight : Nat
  divisors : List Nat

/-- Common denominator for both point masses and divisibility probabilities at `q`. -/
def scale (s : Stage) : Nat := s.1 ^ 15 * (10000 - s.2) * (s.1 - 1)

def extend (limit : Nat) (s : Stage) (x : Atom) : List Atom := Id.run do
  let (q, a) := s
  let v := 10000 - a
  let u := scale s
  let mut out := []
  let mut pow := 1
  let mut ds := []
  for e in List.range 15 do
    let n := x.n * pow
    if n > limit then break
    ds := ds ++ x.divisors.map (· * pow)
    let divides := if e = 0 then u else (u / (pow * v)) * 10000
    let point := if e = 0 then (u / (q * v)) * (q * v - 10000)
      else (u / (q * pow * v)) * 10000 * (q - 1)
    out := ⟨n, x.dividesWeight * divides, x.pointWeight * point, ds⟩ :: out
    pow := pow * q
  return out

def atoms (old : List Stage) (limit : Nat) : List Atom :=
  old.foldl (fun xs s => xs.flatMap (extend limit s)) [⟨1,1,1,[1]⟩]

/-- Numerator of the admissible geometric series over `p^depth*(p-1)`. -/
def columnAt (p d : Nat) : Nat → Nat
  | 0 => 1
  | depth+1 => if 13225 ≤ d*p then p^(depth+1) else columnAt p (d*p) depth

def column (p d : Nat) : Nat := columnAt p d 14

/-- Exact rational numerator and denominator, keeping one common denominator per stage. -/
def charge (old : List Stage) (s : Stage) : Nat × Nat := Id.run do
  let (p,a) := s
  let c := p ^ 14
  let den := c * (p - 1)
  let scaleOld := (old.map scale).prod
  let mean := (old.map fun (q,b) => q ^ 15 * ((q - 1) * (10000 - b) + 10000)).prod
  let mut excluded := 0
  let mut shortfall := 0
  for x in atoms old (13224 / p) do
    excluded := excluded + x.dividesWeight * (c - column p x.n)
    let load := (x.divisors.map (column p)).sum
    shortfall := shortfall + x.pointWeight * (a * den - 10000 * load)
  return (10000 * (mean * c - excluded) + shortfall - a * scaleOld * den,
    (10000 - a) * scaleOld * den)

def units (s : Nat × Nat) : Nat := (s.1 * 2^54 + s.2 - 1) / s.2

def charges (old : List Stage) : List Stage → List Nat
  | [] => []
  | s :: ss => units (charge old s) :: charges (old ++ [s]) ss

end CoveringSystems.Early

namespace CoveringSystems.Early

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exact_early_charges : charges [] schedule =
    [397623166921, 16219444645803, 58825274356166, 132415319513605,
     195057345954467, 276643679087072, 325612755750208, 398353623867227,
     436066840940862] := by decide +kernel

theorem early_units : (charges [] schedule).sum = 1839591907282331 := by
  rw [exact_early_charges]
  decide

end CoveringSystems.Early
