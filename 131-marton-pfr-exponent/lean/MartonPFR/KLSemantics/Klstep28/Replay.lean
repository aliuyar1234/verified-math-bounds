import MartonPFR.KLSemantics.Klstep28
import MartonPFR.KLSemantics.Klstep28.Cyclic
import MartonPFR.KLSemantics.Klstep28.Inverse

open Convexity
open scoped Classical

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

inductive RowCase where
  | base (j : Fin entries.size)
  | cyclic (j : Fin cyclicEntries.size)
  | inverse (j : Fin Inverse.inverseEntries.size)

def RowCase.index : RowCase → Nat
  | .base j => entries[j].index
  | .cyclic j => cyclicEntries[j].1.index
  | .inverse j => Inverse.inverseEntries[j].1.index

local instance : NeZero entries.size := ⟨by decide +kernel⟩
local instance : NeZero cyclicEntries.size := ⟨by decide +kernel⟩
local instance : NeZero Inverse.inverseEntries.size := ⟨by decide +kernel⟩

def casesTable : Array RowCase := #[
  .base 0, .base 1, .base 2, .base 3, .base 4, .base 5, .base 6, .base 7, .base 8, .base 9, .base 10, .base 11, .base 12, .base 13, .base 14, .base 15, .base 16, .base 17, .base 18, .base 19, .base 20, .base 21, .base 22, .base 23, .base 24, .base 25, .base 26, .base 27, .base 28, .base 29, .base 30, .base 31, .base 32, .base 33, .base 34, .base 35, .base 36, .base 37, .base 38, .base 39, .base 40, .base 41, .base 42, .base 43, .base 44, .base 45, .base 46, .base 47, .base 48, .base 49, .base 50, .base 51, .base 52, .base 53, .base 54, .base 55, .base 56, .base 57, .base 58, .base 59, .base 60, .base 61, .base 62, .base 63, .base 64, .base 65, .base 66, .base 67, .base 68, .base 69, .base 70, .base 71, .base 72, .base 73, .base 74, .base 75, .base 76, .base 77, .base 78, .base 79, .base 80, .base 81, .base 82, .base 83, .base 84, .base 85, .base 86, .base 87, .base 88, .base 89, .base 90, .base 91, .base 92, .base 93, .base 94, .base 95, .base 96, .base 97, .base 98, .base 99, .base 100, .base 101, .base 102, .base 103, .base 104, .base 105, .base 106, .base 107, .base 108, .base 109, .base 110, .base 111, .base 112, .base 113, .base 114, .base 115, .base 116, .base 117, .base 118, .base 119, .base 120, .base 121, .base 122, .base 123, .base 124, .base 125, .base 126, .base 127, .base 128, .base 129, .base 130, .base 131, .base 132, .base 133, .base 134, .base 135, .base 136, .base 137, .base 138, .base 139, .base 140, .base 141, .base 142, .base 143, .base 144, .base 145, .base 146, .base 147, .base 148, .base 149, .base 150, .base 151, .base 152, .base 153, .base 154, .base 155, .base 156, .inverse 0, .inverse 1, .inverse 2, .inverse 3, .inverse 4, .inverse 5, .inverse 6, .inverse 7, .inverse 8, .inverse 9, .inverse 10, .inverse 11, .inverse 12, .inverse 13, .inverse 14, .inverse 15, .inverse 16, .inverse 17, .inverse 18, .inverse 19, .inverse 20, .inverse 21, .inverse 22, .inverse 23, .inverse 24, .inverse 25, .inverse 26, .inverse 27, .base 157, .base 158, .base 159, .base 160, .base 161, .base 162, .base 163, .base 164, .base 165, .base 166, .base 167, .base 168, .base 169, .base 170, .base 171, .base 172, .base 173, .base 174, .base 175, .base 176, .base 177, .base 178, .base 179, .base 180, .base 181, .base 182, .base 183, .base 184, .base 185, .base 186, .base 187, .base 188, .base 189, .base 190, .base 191, .base 192, .base 193, .base 194, .base 195, .base 196, .base 197, .base 198, .cyclic 0, .cyclic 1, .cyclic 2, .cyclic 3, .cyclic 4, .cyclic 5, .cyclic 6, .cyclic 7, .cyclic 8, .cyclic 9, .cyclic 10, .cyclic 11, .cyclic 12, .cyclic 13, .cyclic 14, .cyclic 15, .cyclic 16, .cyclic 17, .cyclic 18, .cyclic 19, .cyclic 20, .cyclic 21, .cyclic 22, .cyclic 23, .cyclic 24, .cyclic 25, .cyclic 26, .cyclic 27, .cyclic 28, .cyclic 29, .cyclic 30, .cyclic 31, .cyclic 32, .cyclic 33, .cyclic 34, .cyclic 35, .cyclic 36, .cyclic 37, .cyclic 38, .cyclic 39, .cyclic 40, .cyclic 41, .cyclic 42, .cyclic 43
]

theorem casesSize : casesTable.size + 1 = weights.size := by decide +kernel
theorem casesChecked : ∀ i : Fin casesTable.size, casesTable[i].index = i.val+1 := by decide +kernel

abbrev CyclicPremises {G : Type} [Fintype G] [AddCommGroup G] (P : StdSimplex ℝ G) :=
  ∀ j : Fin cyclicEntries.size, KLCyclicLicense P
    (cyclicEntries[j].2.a/(cyclicEntries[j].2.den:ℝ)) (cyclicEntries[j].2.b/(cyclicEntries[j].2.den:ℝ))

theorem allRows {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (P : StdSimplex ℝ G) (cap : UniversalKL (Inverse.capNumerator/(Inverse.capDenominator:ℝ)))
    (curve : CyclicPremises P) (i : Nat) (hi : 0 < i) (hs : i < weights.size) :
    0 ≤ evaluate columns (fun j => EntropyView.meaning table P j) i := by
  let k : Fin casesTable.size := ⟨i-1,by have := casesSize; omega⟩
  have he : casesTable[k].index = i := (casesChecked k).trans (by dsimp [k]; omega)
  rw [← he]
  cases casesTable[k] with
  | base j => exact linked_nonnegative P j
  | cyclic j => exact cyclicRow_nonnegative P j (curve j)
  | inverse j => exact Inverse.inverseRow_nonnegative P j cap

theorem optimum_of_stages {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (P : StdSimplex ℝ G) (cap : UniversalKL (Inverse.capNumerator/(Inverse.capDenominator:ℝ)))
    (curve : CyclicPremises P) : optimum P ≤ klExponent * ruzsaDistance P P := by
  apply law_terminal_bound
  intro i hi hs _
  have E (j : Fin columns.size) : EntropyView.meaning table P j = lawValuation P j := by
    simp only [EntropyView.meaning,lawValuation,table_agrees j]
  simpa only [E] using allRows P cap curve i hi hs

end MartonPFR.Certificate.Klstep28.Semantic
