import ReedConjecture.GramCache
namespace Reed.Bitmap
open Flags

/-- Each cell contains the sum of its labellings, separately for every graph.
Traverse the matrix once. The vector is indexed in canonical flag-code order. -/
def matrixSquare (t rt unit : Nat) (vec : List Int) : Rat :=
  let v := fun code => vec[(flagAlphabet t).idxOf code]?.getD 0
  let value := (gramTable t rt).foldl (fun sum (i,j,g) => sum + v i * v j * (g:Int)) 0
  (value:Rat)/(unit:Rat)^2

def compileRow : Key → Entry
  | .square t rt unit vec => ⟨matrixSquare t rt unit vec,0,0,.zero⟩
  | k => compile cachedGram k

def matchesRow (r : Row) (k : Key) : Bool :=
  let actual := compileRow k
  actual.base == packedRat r.base && actual.anchor == packedRat r.anchor &&
    actual.clique == packedRat r.clique &&
    r.offer == (match k with | .offer _ => true | _ => false) &&
    decide (r.cost = actual.cost)
end Reed.Bitmap
