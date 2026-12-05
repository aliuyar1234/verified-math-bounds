import MinimumOverlap.Dual

namespace MinimumOverlap.Certificate.Dual.Packed

def bits : Nat := 240
def radix : Nat := 2^bits
def bias : Nat := radix/2
def place (j : Nat) : Nat := 1 <<< (bits*j)

def tentCode (center width : Nat) : Int :=
  let ones := (place width - 1) / (radix-1)
  (place (center+1-width) * ones^2 : Nat)

def centralCode : Int := (List.range 24).foldl (fun w i =>
  w + ((if i = 0 then 24 else 2*(24-i)) * place i : Nat)) 0

def moveCode : Move → Int
  | .triangle j k q => (q : Int)*((place j : Int)+place k-place (j+k))
  | .small j q => (q : Int)*((3*j : Nat)-(place j : Int))
  | .dilate j w m q => (q : Int)*((m^3 : Nat)*tentCode (j*w) w-tentCode (j*w*m) (w*m))

def moveSize : Move → Nat
  | .triangle _ _ q => 3*q
  | .small j q => (3*j+1)*q
  | .dilate _ w m q => q*(m^3*w^2+(w*m)^2)

def code (xs : List Int) : Int :=
  xs.foldr (fun a z => a + (radix : Int)*z) 0

def sizeBound (base : Array Int) (l u : Nat) (moves : List Move) : Nat :=
  moves.foldl (fun a m => a + moveSize m)
    (base.foldl (fun a w => a + w.natAbs) (24^2*(l+u)))

def totalCode (base : Array Int) (l u : Nat) (moves : List Move) : Int :=
  moves.foldl (fun z m => z + moveCode m)
    (code base.toList + ((l:Int)-u)*centralCode)

def positiveDigits (width : Nat) (packed : Nat) : Int :=
  match width with
  | 0 => 0
  | k+1 => max 0 ((packed % radix : Nat) - (bias:Int)) +
      positiveDigits k (packed / radix)

def biasCode : Nat → Int
  | 0 => 0
  | k+1 => bias + (radix : Int)*biasCode k

def positiveCoefficients (n : Nat) (p : Int) : Int :=
  positiveDigits n (p+biasCode n).toNat

def checkedBound (base : Array Int) (cost : Int) (l u : Nat)
    (branchCost : Int) (moves : List Move) : Int :=
  cost + branchCost + positiveCoefficients base.size (totalCode base l u moves)

end MinimumOverlap.Certificate.Dual.Packed
