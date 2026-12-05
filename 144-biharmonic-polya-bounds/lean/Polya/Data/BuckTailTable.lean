import Polya.Data.BuckTailBatch01
import Polya.Data.BuckTailBatch02
import Polya.WeakDual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Polya.Dual
def BuckTailFees : Array Int := ints% "0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
def BuckTailValue : ℚ := 0/massScale
theorem BuckTailEntry (P : Primal buckSpec) (k : Fin 20) : baseScore buckSpec true k (P.X true k) buckBase ≤ (BuckTailValue:ℝ) * ∑ h : Fin 6, P.X true k h 0 := by
  fin_cases k
  · apply tail_cell_cost P BuckTail000.witness (by decide +kernel) (by decide +kernel) _ BuckTail000.zero_constant
    intro h; exact (BuckTail000.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail001.witness (by decide +kernel) (by decide +kernel) _ BuckTail001.zero_constant
    intro h; exact (BuckTail001.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail002.witness (by decide +kernel) (by decide +kernel) _ BuckTail002.zero_constant
    intro h; exact (BuckTail002.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail003.witness (by decide +kernel) (by decide +kernel) _ BuckTail003.zero_constant
    intro h; exact (BuckTail003.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail004.witness (by decide +kernel) (by decide +kernel) _ BuckTail004.zero_constant
    intro h; exact (BuckTail004.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail005.witness (by decide +kernel) (by decide +kernel) _ BuckTail005.zero_constant
    intro h; exact (BuckTail005.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail006.witness (by decide +kernel) (by decide +kernel) _ BuckTail006.zero_constant
    intro h; exact (BuckTail006.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail007.witness (by decide +kernel) (by decide +kernel) _ BuckTail007.zero_constant
    intro h; exact (BuckTail007.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail008.witness (by decide +kernel) (by decide +kernel) _ BuckTail008.zero_constant
    intro h; exact (BuckTail008.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail009.witness (by decide +kernel) (by decide +kernel) _ BuckTail009.zero_constant
    intro h; exact (BuckTail009.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail010.witness (by decide +kernel) (by decide +kernel) _ BuckTail010.zero_constant
    intro h; exact (BuckTail010.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail011.witness (by decide +kernel) (by decide +kernel) _ BuckTail011.zero_constant
    intro h; exact (BuckTail011.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail012.witness (by decide +kernel) (by decide +kernel) _ BuckTail012.zero_constant
    intro h; exact (BuckTail012.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail013.witness (by decide +kernel) (by decide +kernel) _ BuckTail013.zero_constant
    intro h; exact (BuckTail013.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail014.witness (by decide +kernel) (by decide +kernel) _ BuckTail014.zero_constant
    intro h; exact (BuckTail014.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail015.witness (by decide +kernel) (by decide +kernel) _ BuckTail015.zero_constant
    intro h; exact (BuckTail015.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail016.witness (by decide +kernel) (by decide +kernel) _ BuckTail016.zero_constant
    intro h; exact (BuckTail016.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail017.witness (by decide +kernel) (by decide +kernel) _ BuckTail017.zero_constant
    intro h; exact (BuckTail017.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail018.witness (by decide +kernel) (by decide +kernel) _ BuckTail018.zero_constant
    intro h; exact (BuckTail018.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P BuckTail019.witness (by decide +kernel) (by decide +kernel) _ BuckTail019.zero_constant
    intro h; exact (BuckTail019.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
end Polya.Dual
