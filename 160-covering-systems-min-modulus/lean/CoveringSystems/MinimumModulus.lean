import CoveringSystems.Round5.CoverFromBank
import CoveringSystems.Round5.Rough.Certified.P29
import CoveringSystems.Round5.Rough.Root.Join

namespace CoveringSystems

theorem erdos_minimum_modulus_le_13224
    (S : List (Nat × Int))
    (hmod : ∀ p ∈ S, 1 < p.1)
    (hdist : (S.map Prod.fst).Nodup)
    (hcov : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ (n - p.2)) :
    ∃ p ∈ S, p.1 ≤ 13224 :=
  SavingLedger.Computed.Round5.cover_of_bank
    (fun H hH => SavingLedger.Round5Receipt.Early.fromFirst
      (SavingLedger.Round5Receipt.Early.bankAt29 (H := H) (Nat.le_trans (by decide) hH)))
    S hmod hdist hcov

end CoveringSystems
