import CoveringSystems.BandGrid
import CoveringSystems.BandParameters

namespace CoveringSystems.BandSieve
open StrikeGrid PrimeIndex HeightAtoms

def upProduct (x y : Nat) := ceilQuot (x*y) scale

def powerUp (base n : Nat) : Nat :=
  if n=0 then scale else
    let half := powerUp base (n/2)
    let square := upProduct half half
    if n%2=0 then square else upProduct square base
termination_by n
decreasing_by omega

private theorem scale_product {u v : Rat} {x y : Nat} (hv : 0≤v)
    (hx : u*(scale:Rat)≤(x:Rat)) (hy : v*(scale:Rat)≤(y:Rat)) :
    u*v*(scale:Rat)≤(upProduct x y:Rat) := by
  apply roundUp (by decide : 0<scale)
  have h1 := Rat.mul_le_mul_of_nonneg_right hx (Rat.mul_nonneg hv (Rat.natCast_nonneg (a:=scale)))
  have h2 := Rat.mul_le_mul_of_nonneg_left hy (Rat.natCast_nonneg (a:=x))
  rw [Rat.natCast_mul]
  grind only

private theorem powAdd (u : Rat) (m n : Nat) : u^(m+n)=u^m*u^n := by
  induction n with
  | zero => simp [Rat.mul_one]
  | succ n ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

theorem powerUp_sound {u : Rat} (nonneg : 0≤u) (base : Nat) (bound : u*(scale:Rat)≤(base:Rat)) (n : Nat) :
    u^n*(scale:Rat)≤(powerUp base n:Rat) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [powerUp]
    by_cases zero : n=0
    · simp [zero,Rat.one_mul]
    · simp only [ite_eq_right zero]
      have smaller : n/2<n := by omega
      have h := ih (n/2) smaller
      have square := scale_product (Rat.pow_nonneg nonneg) h h
      by_cases even : n%2=0
      · rw [ite_eq_left even]
        have eq : u^n=u^(n/2)*u^(n/2) := (congrArg (u^·) (show n=n/2+n/2 by omega)).trans (powAdd ..)
        rwa [eq]
      · rw [ite_eq_right even]
        have mixed := scale_product nonneg square bound
        have eq : u^n=(u^(n/2)*u^(n/2))*u := by
          calc
            _ = u^(n/2+n/2+1) := congrArg (u^·) (by omega)
            _ = _ := by rw [Rat.pow_succ,powAdd]
        rwa [eq]

structure Packet where
  doubles : Nat → Nat
  triples : Nat → Nat
  rest : Nat

def parameters (lo hi n a s : Nat) : Packet :=
  let den := 10000-a
  let full := ceilQuot (scale*den*(lo-1)) (den*(lo-1)-10000*n)
  let many := ceilQuot (full*(n*20000)^9) ((den*lo)^9*factorial 9)
  let two := ceilQuot (full*(n*30000)^2) (2*(den*lo^2)^2)
  let four := ceilQuot (full*n*10000*(4*(lo-1)+1)) (den*lo^3*(lo-1))
  let z := powerUp (ceilQuot (scale*(den*s-10000*n)) (den*s)) n
  let odds := ceilQuot (scale*20000*(n*(den*(lo+hi)-10000)-den*s)) ((den*lo-10000)*(den*hi-10000))
  ⟨fun j => ceilQuot (z*odds^j) (factorial j*scale^j),
   fun j => ceilQuot (z*odds^j*n*30000) (factorial j*scale^j*lo*(den*lo-10000)),many+two+four⟩

def interpolate (g : Grid) (r : Nat → Nat) (i d : Nat) :=
  if d=1 then r i else blend g r (g.place d i) d (g.x i)

def nextCell (g : Grid) (r : Nat → Nat) (P : Packet) (i : Nat) :=
  ceilQuot (P.rest*r 0+
    ((List.range 9).map (fun j => P.doubles j*interpolate g r i (2^j)+P.triples j*interpolate g r i (3*2^j))).sum) scale

end CoveringSystems.BandSieve
