namespace AmbidextrousSofa.Radix

/-- 96-bit signed lanes are sufficient when the sum of absolute contributions
at a coordinate is less than 2^95. -/
def base : Int := 79228162514264337593543950336
def half : Int := 39614081257132168796771975168


def low (v : Int) := (v+half)%base-half
def shift (v : Int) := (v+half)/base


def upperBox : List (Int × Int) → Int → Int
  | [], _ => 0
  | (l,u)::bs, v =>
    let a := low v
    a*(if a < 0 then l else u) + upperBox bs (shift v)


structure Row where
  code : Int
  cap : Int
  rhs : Int

def Row.addMul (r : Row) (w : Nat) (s : Row) : Row :=
  ⟨r.code+w*s.code,r.cap+w*s.cap,r.rhs+w*s.rhs⟩


/-- The arithmetic answer includes the grid-scaled objective constant. -/
def upper (bs : List (Int × Int)) (o r : Row) : Int :=
  o.rhs+r.rhs+upperBox bs (o.code-r.code)


def sparseRow (rhs : Int) : List (Nat × Int) → Row
  | [] => ⟨0,0,rhs⟩
  | (i,a)::ts =>
    let r := sparseRow rhs ts
    ⟨a*(Int.ofNat (1 <<< (96*i)))+r.code,(a.natAbs:Int)+r.cap,rhs⟩

inductive Bank where
  | leaf (row : Row)
  | branch (pivot : Nat) (left right : Bank)

def Bank.get (i : Nat) : Bank → Row
  | .leaf r => r
  | .branch pivot l r => if i < pivot then l.get i else r.get i

/-- Each 56-bit word contains a 16-bit row number and a 40-bit integer weight. -/
def aggregate (bank : Bank) : Nat → Nat → Row → Row
  | 0, _, total => total
  | n+1, blob, total => aggregate bank n (blob >>> 56)
    (total.addMul ((blob >>> 16) % 1099511627776) (bank.get (blob % 65536)))

def check (bank : Bank) (bs : List (Int × Int)) (count blob : Nat) (obj : Row)
    (expected limit : Int) : Bool :=
  let r := aggregate bank count blob ⟨0,0,0⟩
  decide (obj.cap+r.cap < half) && (upper bs obj r == expected) && decide (expected ≤ limit)

/-- Region 8*m+e identifies a two-turn case; region 64 is the common core.
A zero sign marks a terminal check. Other records retain the original form,
direction and integer endpoint for the contraction. -/
structure Record where
  region : Nat
  event : Nat
  form : Nat
  sign : Int
  endpoint : Int
  bounds : List (Int × Int)
  count : Nat
  blob : Nat
  objective : Row
  expected : Int
  limit : Int

def Record.passes (r : Record) (bank : Bank) : Bool :=
  check bank r.bounds r.count r.blob r.objective r.expected r.limit

end AmbidextrousSofa.Radix
