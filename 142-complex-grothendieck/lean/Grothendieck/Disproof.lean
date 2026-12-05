import Grothendieck.HelperData.All
import Grothendieck.LayerData.Physical21
import Grothendieck.LayerData.Physical22
import Grothendieck.LayerData.Physical23
import Grothendieck.LayerData.Physical25
import Grothendieck.LayerData.Physical26

namespace Grothendieck

theorem haagerup_conjecture_disproof :
    IsGrothendieckBound (candidate : ℝ) ∧
    complexGrothendieckConstant ≤ candidate ∧
    complexGrothendieckConstant < haagerupGamma⁻¹ :=
  Harmonic.Data.comparison_of_angular_rows Harmonic.Data.physicalInput
    Harmonic.Data.fitted21 Harmonic.Data.fitted22 Harmonic.Data.fitted23
    Harmonic.Data.fitted25 Harmonic.Data.fitted26

end Grothendieck
