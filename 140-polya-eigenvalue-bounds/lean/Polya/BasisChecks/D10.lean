import Polya.ModalBasis
import Polya.Bernstein.D10.Model
import Polya.BasisChecks.D3

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem local_basis_checked : canonicalRows model.localBasis (localSlots 3) = true :=
  Polya.Bernstein.D3.local_basis_checked

theorem global_basis_checked : canonicalRows model.globalBasis (globalSlots 3) = true :=
  Polya.Bernstein.D3.global_basis_checked

end Polya.Bernstein.D10
