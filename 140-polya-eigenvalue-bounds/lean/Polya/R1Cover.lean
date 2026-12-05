import Polya.R1Arithmetic

namespace Polya.R1

/-- Adjacent certified intervals, with their total cost in units of 10⁻¹⁸. -/
inductive Cover (z : Trial) : ℚ → ℚ → ℕ → Prop
  | chunk {l r ticks} (cs : List Cell) (hc : checkCells z l cs r ticks = true) :
      Cover z l r ticks
  | join {l m r a b} (left : Cover z l m a) (right : Cover z m r b) :
      Cover z l r (a+b)

end Polya.R1
