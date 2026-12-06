import CoveringSystems.CountBlocks.C00
import CoveringSystems.CountBlocks.C01
import CoveringSystems.CountBlocks.C02
import CoveringSystems.CountBlocks.C03
import CoveringSystems.CountBlocks.C04
import CoveringSystems.CountBlocks.C05
import CoveringSystems.CountBlocks.C06
import CoveringSystems.CountBlocks.C07
import CoveringSystems.CountBlocks.C08
import CoveringSystems.CountBlocks.C09
import CoveringSystems.CountBlocks.C10
import CoveringSystems.CountBlocks.C11
import CoveringSystems.CountBlocks.C12
import CoveringSystems.CountBlocks.C13
import CoveringSystems.CountBlocks.C14
import CoveringSystems.CountBlocks.C15
import CoveringSystems.CountBlocks.C16
import CoveringSystems.CountBlocks.C17
import CoveringSystems.CountBlocks.C18

namespace CoveringSystems.PrimeCount

theorem full_strikes : strikeBlock 300000000 1 17321 300000000=16250335 := by
  rw [show 17321=128+17193 by decide,strike_append,strike00]
  rw [show 17193=128+17065 by decide,strike_append,strike01]
  rw [show 17065=128+16937 by decide,strike_append,strike02]
  rw [show 16937=128+16809 by decide,strike_append,strike03]
  rw [show 16809=128+16681 by decide,strike_append,strike04]
  rw [show 16681=128+16553 by decide,strike_append,strike05]
  rw [show 16553=128+16425 by decide,strike_append,strike06]
  rw [show 16425=128+16297 by decide,strike_append,strike07]
  rw [show 16297=256+16041 by decide,strike_append,strike08]
  rw [show 16041=256+15785 by decide,strike_append,strike09]
  rw [show 15785=256+15529 by decide,strike_append,strike10]
  rw [show 15529=256+15273 by decide,strike_append,strike11]
  rw [show 15273=384+14889 by decide,strike_append,strike12]
  rw [show 14889=384+14505 by decide,strike_append,strike13]
  rw [show 14505=384+14121 by decide,strike_append,strike14]
  rw [show 14121=896+13225 by decide,strike_append,strike15]
  rw [show 13225=2048+11177 by decide,strike_append,strike16]
  rw [show 11177=3856+7321 by decide,strike_append,strike17]
  exact strike18

theorem count_at_cutoff : pi 300000000 = 16252325 := by
  have he := strike_correct 300000000 0 17321 (by decide)
  rw [phi_zero] at he
  change strikeBlock 300000000 1 17321 300000000 = phi 300000000 17321 at he
  have h := phi_square (k := 17321) (n := 300000000) (by decide) (by decide) (by decide)
  have hc : rank 17321=1991 := by decide +kernel
  rw [← rank_correct (by decide),hc,← he,full_strikes] at h; omega

theorem finiteStage_count_at_cutoff (H : Nat) : (R4.finiteStages 300000000 H).length=16252325 :=
  (finiteStage_count _ H).trans count_at_cutoff

end CoveringSystems.PrimeCount
