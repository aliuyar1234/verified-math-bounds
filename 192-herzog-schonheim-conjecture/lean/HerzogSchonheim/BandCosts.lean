module

public import HerzogSchonheim.BandFees
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Rational bounds for restricted sets of marks -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {n : ℕ}


set_option maxHeartbeats 8000000

theorem u28_charge : Charge [2, 21] {2,4,6,8,10,12,14,16,18,20,21} 22 (12901/100000) := by
  decide +kernel

theorem u21_charge : Charge [3, 14] {3,6,9,12,14,15,18,21,24,27,28} 29 (1703/12500) := by
  decide +kernel

theorem allThree_charge : Charge [3] {3,6,9,12,15,18,21,24,27,30,36,42} 43 (14423/100000) := by
  decide +kernel

theorem dbl_charge : Charge [3, 10] {3,6,9,10,12,15,18,20,21,24} 25 (6629/50000) := by
  decide +kernel

theorem triple_charge : Charge [6, 10, 15] {6,10,12,15,18,20,24,30,36,40,42,45} 46 (1427/10000) := by
  decide +kernel

theorem absTriple_charge : Charge [10, 15, 24, 36, 54] {10,15,20,24,30,36,40,45,48,50,54} 55 (7307/50000) := by
  decide +kernel

theorem absEven_charge : Charge [10, 16, 24, 36, 54] {10,16,20,24,30,32} 33 (14167/100000) := by
  decide +kernel

theorem absMixed_charge : Charge [10, 15, 16, 24, 36, 54] {} 1 (1251/10000) := by
  decide +kernel

theorem absSingle_charge : Charge [10, 15, 16, 24, 27, 36] {} 1 (61/500) := by
  decide +kernel

theorem absThree_charge : Charge [15, 24, 27, 30, 36] {} 1 (16/125) := by
  decide +kernel

theorem absDouble_charge : Charge [10, 15, 24, 27, 36] {} 1 (61/500) := by
  decide +kernel

theorem lastTen_charge : Charge [2, 5] {2,4,5,6,8,10,12,14,15,16,18,20,24} 25 (1263/10000) := by
  decide +kernel

theorem lastPair_charge : Charge [5, 6] {5,6,10,12,15,18,20,24,25,30,35} 36 (1381/10000) := by
  decide +kernel

end HerzogSchonheim.Exponents.Family
