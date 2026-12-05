import Std

namespace FractionalChromatic.Moment

/-- At fixed total exponent k, all entries have the same denominator. Entries
    are ordered by support size s starting at three. -/
structure Row where
  den : Nat
  nums : List Nat

def parents (d k s den : Nat) : List Nat → List Nat
  | a :: b :: rest =>
    (den + (k-1)*a + ((d-1)*(k-s)-1)*b) :: parents d k (s+1) den (b :: rest)
  | _ => []

def row (d : Nat) : Nat → Row
  | 0 => ⟨1, List.replicate 25 0⟩
  | t+1 =>
    let child := row d t
    let k := 27-t
    ⟨d*k*child.den, parents d k 3 child.den child.nums⟩

def rootNum (d : Nat) := (row d 24).nums.headD 0
def rootDen (d : Nat) := (row d 24).den
def root (d : Nat) : Rat := (rootNum d : Rat) / rootDen d

theorem parents_get (d k s den : Nat) (l : List Nat) (i : Nat) (hi : i+1 < l.length) :
    (parents d k s den l)[i]?.getD 0 =
      den + (k-1)*(l[i]?.getD 0) + ((d-1)*(k-(s+i))-1)*(l[i+1]?.getD 0) := by
  induction i generalizing l s with
  | zero => cases l with
    | nil => simp at hi
    | cons a l => cases l <;> simp_all [parents]
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a l =>
      cases l with
      | nil => simp at hi
      | cons b tail =>
        simpa [parents, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (s+1) (b :: tail) (by simpa using hi)

end FractionalChromatic.Moment
