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

import Grothendieck.HarmonicWitness
import Grothendieck.RadialSample
import Grothendieck.CoefficientEnclosures
import Grothendieck.HarmonicTail
import Grothendieck.RadialRecurrence
import Grothendieck.PureSeries
import Grothendieck.LeadingGain
import Grothendieck.FiniteGain
import Grothendieck.HighSample
import Grothendieck.RadialBlock
import Grothendieck.AngularLookup
import Grothendieck.AngularProduct
import Grothendieck.RationalDebt
import Grothendieck.PolynomialPacking
import Grothendieck.RadialData.Mode00
import Grothendieck.RadialData.Mode01
import Grothendieck.HelperData.All
import Grothendieck.LayerData.Physical23
import Grothendieck.RadialData.AllModes
import Grothendieck.GroupTables
import Grothendieck.Disproof

namespace Grothendieck.Witness

/-- Rational arithmetic for the six-row evaluator's displayed outward targets. -/
theorem numerical_margin :
    (candidate : ℚ) * (0.71200592510 - 0.00003936352 - 0.00000236627) =
      1 + 35498065667 / 10000000000000000 := by
  norm_num [candidate]

end Grothendieck.Witness
