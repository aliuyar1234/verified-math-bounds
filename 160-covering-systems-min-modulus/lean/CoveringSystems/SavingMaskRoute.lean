import CoveringSystems.SavingPackedRoute

namespace CoveringSystems.SavingLedger.PackedLanes.Monotone

structure Switch where
  distance : Nat
  higher : Bool
  mask : Nat

/-- Spread the bits of a compact selector to the lowest bit of each full field. -/
def spread (bits depth raw : Nat) : Nat :=
  let count := 2^depth
  (List.range depth).reverse.foldl (fun x k =>
    let g := 2^k
    let mask := (2^g-1)*((2^(bits*count)-1)/(2^(bits*g)-1))
    (x ||| (x <<< ((bits-1)*g))) &&& mask) raw

def Switch.move (bits depth : Nat) (s : Switch) : Move :=
  let raw := spread bits depth s.mask
  let width := (2^bits)^s.distance
  let selected := if s.higher then raw else raw/width*width
  fromExpanded bits (2^depth) s.distance s.higher selected

theorem Switch.valid {bits : Nat} (pos : 0<bits) (depth : Nat) (s : Switch) :
    (s.move bits depth).Valid bits := by
  apply fromExpanded_valid pos
  cases s.higher with
  | true => exact Or.inl rfl
  | false => right; simp

private def parity (depth value : Nat) :=
  (List.range depth).foldl (fun a j => a ^^^ (a <<< (2^j))) value

/-- Move selected fields into consecutive positions. Each saved pair records
both the upward and the downward version of the same switch. -/
def compression (depth selected : Nat) : List (Switch × Switch) :=
  let allBits := 2^(2^depth)-1
  let (_,_,pairs) := (List.range depth).foldl (fun (t : Nat × Nat × List (Switch × Switch)) k =>
    let (active,holes,saved) := t
    let p := parity depth holes &&& allBits
    let src := p &&& active
    let d := 2^k
    let dst := src >>> d
    let pair : Switch × Switch := (⟨d,true,dst⟩, ⟨d,false,src⟩)
    ((active ^^^ src) ||| dst, holes &&& (allBits ^^^ p), pair::saved))
    (selected, ((allBits ^^^ selected) <<< 1) &&& allBits, [])
  pairs.reverse

private def fillRuns (depth count starts : Nat) : List Switch :=
  let cap := 2^count-1
  let (_,moves) := (List.range depth).foldl (fun (t : Nat × List Switch) k =>
    let (active,saved) := t
    let d := 2^k
    let add := (active <<< d) &&& (cap ^^^ active) &&& cap
    (active ||| add, ⟨d,false,add⟩::saved)) (starts,[])
  moves.reverse

/-- The selected child positions and the starting positions of output runs
are the only two stored bitsets. All switch masks are computed from them. -/
def plan (bits depth count selected starts : Nat) : List Move :=
  let take := (compression depth selected).map Prod.fst
  let place := (compression depth starts).reverse.map Prod.snd
  let copies := fillRuns depth count starts
  ((take++place++copies).filter (fun s => s.mask != 0)).map (Switch.move bits depth)

theorem plan_valid {bits : Nat} (pos : 0<bits) (depth count selected starts : Nat) :
    ∀ m ∈ plan bits depth count selected starts, m.Valid bits := by
  intro m hm
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hm
  exact s.valid pos depth

private theorem encode_snoc (b n : Nat) (f : Nat → Nat) :
    encode b (n+1) f = encode b n f + b^n * f n := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode, ih (fun i => f (i+1))]
    change f 0 + b*(encode b n (fun i => f (i+1)) + b^n*f (n+1)) =
      (f 0+b*encode b n (fun i => f (i+1))) + b^(n+1)*f (n+1)
    rw [Nat.mul_add, Nat.pow_succ, Nat.mul_comm (b^n) b, Nat.mul_assoc b (b^n), Nat.add_assoc]

/-- The arithmetic progression of child identities has a closed packed word. -/
def identities (bits n : Nat) := (n*(2^bits)^n-units bits n)/(2^bits-1)

theorem identities_eq {bits : Nat} (positive : 0<bits) (n : Nat) :
    identities bits n = encode (2^bits) n (fun i => i+1) := by
  let B:=2^bits
  have large : 1<B := Nat.one_lt_two_pow (by omega)
  have recurrence (k : Nat) : encode B k (fun i => i+1)*(B-1) + encode B k (fun _ => 1) = k*B^k := by
    induction k with
    | zero => simp [encode]
    | succ k ih =>
      rw [encode_snoc, encode_snoc B k (fun _ => 1), Nat.mul_one,Nat.add_mul]
      have part : k*B^k+B^k=B^k*(k+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm k]
      have total : (B^k*(k+1))*(B-1)+B^k*(k+1)=(B^k*(k+1))*B := by
        rw [←Nat.mul_succ, show (B-1).succ=B by omega]
      rw [Nat.pow_succ, ←Nat.mul_assoc, Nat.mul_comm (k+1) (B^k)]
      omega
  unfold identities
  rw [units_eq positive]
  change (n*B^n-encode B n (fun _ => 1))/(B-1)=_
  rw [←recurrence n, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem price_lookup {bits depth count selected starts inputSize expected} (pos : 0<bits)
    (fits : inputSize<2^bits) (receipt :
      route bits (plan bits depth count selected starts) (identities bits inputSize) % (2^bits)^count = expected)
    (word i : Nat) (index : i<count) (present : 0<digit (2^bits) expected i) :
    digit (2^bits) (route bits (plan bits depth count selected starts) word) i =
      digit (2^bits) word (digit (2^bits) expected i-1) :=
  checked_lookup (plan_valid pos depth count selected starts) fits (by rwa [←identities_eq pos]) word i index present

end CoveringSystems.SavingLedger.PackedLanes.Monotone
