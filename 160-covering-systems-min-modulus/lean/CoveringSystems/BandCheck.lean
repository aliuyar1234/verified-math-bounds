import CoveringSystems.BandFixed
import CoveringSystems.BandSieve.InitialCurve

namespace CoveringSystems.BandSieve
open StrikeGrid HeightAtoms

structure Coefficients where
  w : Nat
  v : Nat
  rest : Nat

def Coefficients.packet (k : Coefficients) : Packet := ⟨field 64 k.w,field 64 k.v,k.rest⟩

def coeffCheck (lo hi n a s : Nat) (k : Coefficients) :=
  let computed := parameters lo hi n a s
  decide (computed.rest≤k.rest) && (List.range 9).all (fun j => decide
    (computed.doubles j≤k.packet.doubles j ∧ computed.triples j≤k.packet.triples j))

def cellCheck (g : Grid) (old new : Nat → Nat) (k : Coefficients) (l n : Nat) :=
  (List.range' l n).all (fun i => decide (nextCell g old k.packet i≤new i))

theorem cellCheck_join {g old new k l a b} (left : cellCheck g old new k l a=true)
    (right : cellCheck g old new k (l+a) b=true) : cellCheck g old new k l (a+b)=true := by
  unfold cellCheck at *
  rw [← List.range'_append_1,List.all_append,left,right]; rfl

def priceAt (g : Grid) (r : Nat → Nat) (i p a : Nat) :=
  let t := a*(p-1)
  let width := g.x (i+1)-g.x i
  let offset := t-10000*g.x i
  ceilQuot ((10000*width-offset)*r i+offset*r (i+1)) (width*(10000-a)*(p-1))

def blockPrice (g : Grid) (old : Nat → Nat) (k : Coefficients) (lo hi a n s left right : Nat) :=
  let upper := nextCell g old k.packet
  let X := priceAt g upper left lo a
  let Y := priceAt g upper right hi a
  let x := priceAt g old left lo a
  let y := priceAt g old right hi a
  let length := hi-lo
  if length=0 then X else
    let early := n*(n+1)/2
    let late := n*(n-1)/2
    let off := s-n*lo
    let low := max ((n-1)*off/2) (n*off-early*length)
    let high := min (late*length) ((n-1)*off)
    let chord (j : Nat) :=
      let b := n*off-j
      ceilQuot ((early*length-b)*x+b*y+(late*length-j)*X+j*Y) (n*length)
    max (chord low) (chord high)

end CoveringSystems.BandSieve
