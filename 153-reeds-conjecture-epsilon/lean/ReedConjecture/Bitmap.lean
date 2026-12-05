import ReedConjecture.Partition
import ReedConjecture.Flags
namespace Reed.Bitmap
open Six Flags

/-- Slot 1024i+j holds labelling j of representative i. All six labels are permuted.
The last 304 slots per graph are padding and never participate in a count. -/
def slots : Nat := (2^(1024*156)-1)/(2^1024-1)
def live : Nat := slots*(2^720-1)
def pairs := edgesOf (List.range 6)

def inserts (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | x::xs => (a::x::xs) :: (inserts a xs).map (x::·)

def permutations : List Nat → List (List Nat)
  | [] => [[]]
  | a::xs => (permutations xs).flatMap (inserts a)

def permIndex (perm : List Nat) (i j : Nat) :=
  edgeIndex (perm[i]?.getD 0) (perm[j]?.getD 0)

def bitList (ls : List Bool) (stride : Nat) :=
  ls.foldr (fun b acc => (acc <<< stride) + b.toNat) 0

def sourcePlane (e : Nat) :=
  bitList (representatives.map fun r => r.testBit e) 1024

def permutationPlane (i j e : Nat) :=
  bitList ((permutations (List.range 6)).map fun p => permIndex p i j == e) 1

def edgePlane (i j : Nat) :=
  ((List.range 15).map (fun e => sourcePlane e * permutationPlane i j e)).sum

def popLevel (x n : Nat) :=
  let mask := (2^(1024*156)-1)/(2^n+1)
  (x &&& mask) + ((x >>> n) &&& mask)

/-- Each of the 156 independent 1024-bit blocks is replaced by its population count. -/
def populations (mask : Nat) :=
  [1,2,4,8,16,32,64,128,256,512].foldl popLevel mask

/-- Each count is at most 720, so the target spacing of 192 bits suffices. -/
def compress (value : Nat) : Nat :=
  [1,2,4,8,16,32,64,128].foldl (fun x n =>
    let repeatMask := (2^(1024*256)-1)/(2^(2*n*1024)-1)
    let low := x &&& ((2^(n*192)-1)*repeatMask)
    low ||| ((x ^^^ low) >>> (n*(1024-192)))) value

def counts (mask : Nat) : Nat := compress (populations mask)
end Reed.Bitmap
