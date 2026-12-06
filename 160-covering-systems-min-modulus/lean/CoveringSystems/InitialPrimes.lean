import CoveringSystems.PrimeBlocks.B00
import CoveringSystems.PrimeBlocks.B01
import CoveringSystems.PrimeBlocks.B02
import CoveringSystems.PrimeBlocks.B03
import CoveringSystems.PrimeBlocks.B04
import CoveringSystems.PrimeBlocks.B05
import CoveringSystems.PrimeBlocks.B06
import CoveringSystems.PrimeBlocks.B07
import CoveringSystems.PrimeBlocks.B08
import CoveringSystems.PrimeBlocks.B09
import CoveringSystems.PrimeBlocks.B10
import CoveringSystems.PrimeBlocks.B11
import CoveringSystems.PrimeBlocks.B12
import CoveringSystems.PrimeBlocks.B13
import CoveringSystems.PrimeBlocks.B14
import CoveringSystems.PrimeBlocks.B15

namespace CoveringSystems.R4

theorem initial_prime_catalogue {n : Nat} (hn : n ≤ 100003) : listed n = true ↔ PrimeIndex.IsPrime n := by
  suffices hh : listed n = checkPrime n by rw [hh]; exact checkPrime_spec hn
  by_cases h0 : n < 6250
  · exact block_agrees block00.1 (by omega) h0
  by_cases h1 : n < 12500
  · exact block_agrees block01.1 (by omega) h1
  by_cases h2 : n < 18750
  · exact block_agrees block02.1 (by omega) h2
  by_cases h3 : n < 25000
  · exact block_agrees block03.1 (by omega) h3
  by_cases h4 : n < 31250
  · exact block_agrees block04.1 (by omega) h4
  by_cases h5 : n < 37500
  · exact block_agrees block05.1 (by omega) h5
  by_cases h6 : n < 43750
  · exact block_agrees block06.1 (by omega) h6
  by_cases h7 : n < 50000
  · exact block_agrees block07.1 (by omega) h7
  by_cases h8 : n < 56250
  · exact block_agrees block08.1 (by omega) h8
  by_cases h9 : n < 62500
  · exact block_agrees block09.1 (by omega) h9
  by_cases h10 : n < 68750
  · exact block_agrees block10.1 (by omega) h10
  by_cases h11 : n < 75000
  · exact block_agrees block11.1 (by omega) h11
  by_cases h12 : n < 81250
  · exact block_agrees block12.1 (by omega) h12
  by_cases h13 : n < 87500
  · exact block_agrees block13.1 (by omega) h13
  by_cases h14 : n < 93750
  · exact block_agrees block14.1 (by omega) h14
  exact block_agrees block15.1 (by omega) (by omega)

theorem initial_prime_statistics : statsBlock 0 100004 startStats = ⟨9593, 655181114318944057, 4055902968440⟩ := by
  change statsBlock 0 100004 ⟨0,18014398509481984,1024⟩ = _
  rw [show 100004 = 6250+93754 by decide, block_append, block00.2]
  rw [show 93754 = 6250+87504 by decide, block_append, block01.2]
  rw [show 87504 = 6250+81254 by decide, block_append, block02.2]
  rw [show 81254 = 6250+75004 by decide, block_append, block03.2]
  rw [show 75004 = 6250+68754 by decide, block_append, block04.2]
  rw [show 68754 = 6250+62504 by decide, block_append, block05.2]
  rw [show 62504 = 6250+56254 by decide, block_append, block06.2]
  rw [show 56254 = 6250+50004 by decide, block_append, block07.2]
  rw [show 50004 = 6250+43754 by decide, block_append, block08.2]
  rw [show 43754 = 6250+37504 by decide, block_append, block09.2]
  rw [show 37504 = 6250+31254 by decide, block_append, block10.2]
  rw [show 31254 = 6250+25004 by decide, block_append, block11.2]
  rw [show 25004 = 6250+18754 by decide, block_append, block12.2]
  rw [show 18754 = 6250+12504 by decide, block_append, block13.2]
  rw [show 12504 = 6250+6254 by decide, block_append, block14.2]
  exact block15.2

end CoveringSystems.R4
