import Polya.Data.PlateTailBatch01
import Polya.Data.PlateTailBatch02
import Polya.WeakDual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Polya.Dual
def PlateTailFees : Array Int := ints% "23029037 0 0 0 0 0 0 0 75860100 0 0 0 0 0 0 0 0 0 0 0"
def PlateTailValue : ℚ := 75860100/massScale
theorem PlateTailEntry (P : Primal plateSpec) (k : Fin 20) : baseScore plateSpec true k (P.X true k) plateBase ≤ (PlateTailValue:ℝ) * ∑ h : Fin 6, P.X true k h 0 := by
  fin_cases k
  · apply tail_cell_cost P PlateTail000.witness (by decide +kernel) (by decide +kernel) _ PlateTail000.zero_constant
    intro h; exact (PlateTail000.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail001.witness (by decide +kernel) (by decide +kernel) _ PlateTail001.zero_constant
    intro h; exact (PlateTail001.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail002.witness (by decide +kernel) (by decide +kernel) _ PlateTail002.zero_constant
    intro h; exact (PlateTail002.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail003.witness (by decide +kernel) (by decide +kernel) _ PlateTail003.zero_constant
    intro h; exact (PlateTail003.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail004.witness (by decide +kernel) (by decide +kernel) _ PlateTail004.zero_constant
    intro h; exact (PlateTail004.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail005.witness (by decide +kernel) (by decide +kernel) _ PlateTail005.zero_constant
    intro h; exact (PlateTail005.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail006.witness (by decide +kernel) (by decide +kernel) _ PlateTail006.zero_constant
    intro h; exact (PlateTail006.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail007.witness (by decide +kernel) (by decide +kernel) _ PlateTail007.zero_constant
    intro h; exact (PlateTail007.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail008.witness (by decide +kernel) (by decide +kernel) _ PlateTail008.zero_constant
    intro h; exact (PlateTail008.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail009.witness (by decide +kernel) (by decide +kernel) _ PlateTail009.zero_constant
    intro h; exact (PlateTail009.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail010.witness (by decide +kernel) (by decide +kernel) _ PlateTail010.zero_constant
    intro h; exact (PlateTail010.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail011.witness (by decide +kernel) (by decide +kernel) _ PlateTail011.zero_constant
    intro h; exact (PlateTail011.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail012.witness (by decide +kernel) (by decide +kernel) _ PlateTail012.zero_constant
    intro h; exact (PlateTail012.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail013.witness (by decide +kernel) (by decide +kernel) _ PlateTail013.zero_constant
    intro h; exact (PlateTail013.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail014.witness (by decide +kernel) (by decide +kernel) _ PlateTail014.zero_constant
    intro h; exact (PlateTail014.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail015.witness (by decide +kernel) (by decide +kernel) _ PlateTail015.zero_constant
    intro h; exact (PlateTail015.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail016.witness (by decide +kernel) (by decide +kernel) _ PlateTail016.zero_constant
    intro h; exact (PlateTail016.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail017.witness (by decide +kernel) (by decide +kernel) _ PlateTail017.zero_constant
    intro h; exact (PlateTail017.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail018.witness (by decide +kernel) (by decide +kernel) _ PlateTail018.zero_constant
    intro h; exact (PlateTail018.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
  · apply tail_cell_cost P PlateTail019.witness (by decide +kernel) (by decide +kernel) _ PlateTail019.zero_constant
    intro h; exact (PlateTail019.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))
end Polya.Dual
