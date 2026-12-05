import Grothendieck.Gamma
import Grothendieck.Transfer
import Grothendieck.Gaussian
import Grothendieck.Density
import Grothendieck.Tail
import Grothendieck.Phase
import Grothendieck.Comparison
import Grothendieck.Holomorphic
import Grothendieck.KernelAnalytic
import Grothendieck.Mixture
import Grothendieck.WitnessSeries
import Grothendieck.Charge
import Grothendieck.CircleTail

namespace Grothendieck.Witness

/-- Rational arithmetic for the six-row evaluator's displayed outward targets. -/
theorem numerical_margin :
    (candidate : ℚ) * (0.71200592510 - 0.00003936352 - 0.00000236627) =
      1 + 35498065667 / 10000000000000000 := by
  norm_num [candidate]

end Grothendieck.Witness
