module

public import Track175.Residual.Words

@[expose] public section

/-! Integer tests on 192-bit words. Each row represents one spherical
degree, with the offset coordinate first, then the radial derivative,
then the 19 ordinary radii in reverse order. -/
namespace Track175.Interval.Exact
open Words

def T : ℕ := 2^63
def U : ℕ := 2^86
def O : ℕ := 2^64
def J : ℕ := 2^48
def m : ℕ := 21

def read (y i : ℕ) := (y >>> (192*i)) % B
def get (y i o : ℕ) : ℤ := (read y i:ℤ) - o

def stripesOf (s n : ℕ) := (B^(s*n)-1)/(B^s-1)
def lane (n i : ℕ) := B^i * stripesOf m n
def block (i n : ℕ) := B^i * unitWord n
def fieldMask (q : ℕ) := (B-1)*q
def small (n k y : ℕ) := (y &&& ((2^k-1)*unitWord n)) == y

def guard (n s q : ℕ) (z : ℤ) :=
  let v := ((z + ((2^184+2^s:ℕ):ℤ)*(unitWord n:ℤ)) % (B:ℤ)^n).toNat
  small n 185 v && (v &&& ((B-2^(s+1))*q)) == 2^184*q

def radix : ℤ := 2000*2^64
def scale : ℤ := 6*radix^4

def seed (k : ℤ) : ℤ × ℤ :=
  ((6*k*radix^2 - k^3)*radix, scale - 3*k^2*radix^2)

def step (z : ℤ × ℤ) : ℤ × ℤ :=
  ((2*z.1*z.2) / scale, (z.2^2 - z.1^2) / scale)

def run (k : ℤ) : ℕ → ℤ × ℤ
  | 0 => seed k
  | n+1 => step (run k n)

def trigStep (k : ℕ) :=
  let q := run k 64
  (q.1*U/scale,q.2*U/scale)

def sg (y : ℕ) (n : ℕ) := (y:ℤ) - 2*U*(unitWord n:ℤ)

def trigCheck (k s c : ℕ) :=
  let a := trigStep k
  let u := sg s 3001
  let v := sg c 3001
  small 3001 88 s && small 3001 88 c && get s 0 (2*U) == 0 &&
    get c 0 (2*U) == (U:ℤ) &&
    guard 3000 89 (unitWord 3000)
      (U * sg (s >>> 192) 3000 - (a.2*u+a.1*v)) &&
    guard 3000 89 (unitWord 3000)
      (U * sg (c >>> 192) 3000 - (a.2*v-a.1*u))

def rList : List ℕ := [0,0,1000,1500,1375,1250,1125,1055,1010,978,945,875,750,625,500,375,250,203,125,78,48]
def radius (j : ℕ) := rList[j]?.getD 0

def rows (k : ℕ) := if k < 5625 then 256 else 135
def stride (k : ℕ) := rows k * m

def initial (k s c y j : ℕ) :=
  let r := radius j
  let x : ℤ := k*r
  let u := get y j O
  let v := get y (m+j) O
  decide (|x*(u*2^23) - 2000*get s r (2*U)| ≤ 2^49 ∧
    |x*(v*2^23) - 2000*(u*2^23 - get c r (2*U))| ≤ 2^49) &&
    (decide (270000 ≤ k*r) || get y (255*m+j) O == 0)

def rMask (i : ℕ) :=
  ((List.range m).map fun j => if (radius j).testBit i then B^j else 0).sum

def weightR (n y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => weightR n y i + 2^i * (y &&& fieldMask (stripesOf m n * rMask i))

def weightL (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => weightL y i + 2^i * (y &&& stripes (m*2^i) (2^(7-i)))

def column (n y i : ℕ) : ℤ := (y &&& fieldMask (lane n i) : ℕ) - (O:ℤ)*lane n i

def sumR (n y : ℕ) : ℤ := (weightR n y 11:ℤ) - weightR n (O*unitWord (m*n)) 11

def sumL (y q : ℕ) : ℤ :=
  (weightL (y &&& fieldMask q) 8:ℤ) - weightL (O*q) 8

def shellCheck (k s c y : ℕ) :=
  let n := rows k
  let q := block 2 19 * stripesOf m n
  let w := (y &&& fieldMask q : ℕ) - (O:ℤ)*q
  let r := sumR n y
  let r' := sumR (n-1) (y >>> (192*m))
  let a := (B:ℤ)^m
  let v := (column n y 2) / (B:ℤ)
  let d := (sumL y (lane n 2)) / (B:ℤ)
  small (m*n) 65 y &&
    (y &&& fieldMask (lane n 0)) == O*lane n 0 &&
    (List.range 19).all (fun i => initial k s c y (i+2)) &&
    decide (|(get y 1 O + get y 2 O)*2^23 - get c 1000 (2*U)| ≤ 2^27) &&
    guard (m*n) 26 (unitWord m * block m 1 * stripesOf m (n-2))
      ((k:ℤ)*(a*r+r') - 2000*(2*sumL y q+w)) &&
    guard (m*n) 26 (B^m*lane (n-1) 1)
      (2000*(column n y 1 + d + v) - k*1000*a*v)

def mulMask (n : ℕ) := fieldMask (stripesOf (n+1) n)
def dot (n x A : ℕ) :=
  let t := ((A*x) >>> (192*(n-1))) &&& mulMask n
  let y := t % (B^n-1)
  ((y*x) >>> (192*(n-1))) % B

def part (x M : ℕ) : ℤ := (dot m x M : ℤ) - J * (↑(x%(B-1)) : ℤ)^2

def total : ℕ → List ℕ → ℤ
  | _, [] => 0
  | y, A::As => part (y % B^m) A + total (y >>> (192*m)) As

def mid (x : ℤ) (i : ℕ) :=
  (((x+(B:ℤ)/2*B^i) / (B:ℤ)^i) % B) - (B:ℤ)/2

def testValue (M : List ℕ) (sc : ℤ) (k s c y : ℕ) (z : ℤ) :=
  let t := total y M
  let j := mid (sc*sg s 3001) 3000
  let p := (48250630394-z)*((T:ℤ)^2) + 3136164011*get c 1000 (2*U)*2^40 + t
  decide (|p*k + j*2^7| ≤ 1000*k*(T:ℤ)^2)

def pass (M : List ℕ) (sc : ℤ) (k s c y : ℕ) (z : ℤ) :=
  decide (0 < k ∧ k ≤ 27248) && trigCheck k s c && shellCheck k s c y &&
    testValue M sc k s c y z

end Track175.Interval.Exact
