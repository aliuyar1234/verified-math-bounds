import Polya.ModalBasis
import Polya.Bernstein.D3.Model

namespace Polya.Bernstein.D3
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem local_basis_checked : canonicalRows model.localBasis (localSlots 3) = true :=
  by decide +kernel

theorem global_basis_checked : canonicalRows model.globalBasis (globalSlots 3) = true :=
  by decide +kernel

end Polya.Bernstein.D3
