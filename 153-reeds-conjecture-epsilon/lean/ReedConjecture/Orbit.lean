import Init
namespace Reed.Six

/-- The bit indexed by the labelled graph mask m records membership of m. -/
def fullCube : Nat := 2^32768-1

/-- The plane for edge-bit k has alternating blocks of 2^k zeros and ones. -/
def plane (k : Nat) := (fullCube / (2^(2^k)+1)) <<< (2^k)

def exchange (s i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  let left := s &&& plane a &&& (fullCube ^^^ plane b)
  let right := s &&& plane b &&& (fullCube ^^^ plane a)
  let delta := 2^b-2^a
  (s ^^^ left ^^^ right) ||| (left <<< delta) ||| (right >>> delta)

/-- Lexicographic indexing of the unordered pair, with six vertices numbered from zero. -/
def edgeIndex (u v : Nat) :=
  let a := min u v
  let b := max u v
  a*(11-a)/2 + b-a-1

def transposeLabels (s i j : Nat) : Nat :=
  (List.range 6).foldl (fun acc k =>
    if k == i || k == j then acc
    else exchange acc (edgeIndex i k) (edgeIndex j k)) s

/-- Insert the next label in each available position (the stabilizer chain for S₆). -/
def orbit (representative : Nat) : Nat :=
  (List.range 6).foldl (fun s i =>
    (List.range i).foldl (fun out j => out ||| transposeLabels s i j) s)
    (1 <<< representative)

def partitionCheck (os : List Nat) : Bool :=
  let result := os.foldl (fun (t : Nat × Bool) o =>
    (t.1 ||| o, t.2 && (t.1 &&& o == 0) && (o != 0))) (0,true)
  result.2 && result.1 == fullCube
end Reed.Six
