import Dobrowolski.Certificates.MergeCost
import Dobrowolski.Certificates.Middle.Profiles0
import Dobrowolski.Certificates.Middle.Profiles1
import Dobrowolski.Certificates.Middle.Profiles2
import Dobrowolski.Certificates.Middle.Profiles3
import Dobrowolski.Certificates.Middle.Profiles4
import Dobrowolski.Certificates.Middle.Profiles5
import Dobrowolski.Certificates.Middle.Profiles6
import Dobrowolski.Certificates.Middle.Profiles7

namespace Dobrowolski.Certificates.Middle

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gram_check16 : gramGain 16 2987 := by decide +kernel
theorem gram_check24 : gramGain 24 7396 := by decide +kernel
theorem gram_check32 : gramGain 32 13999 := by decide +kernel
theorem gram_check48 : gramGain 48 34195 := by decide +kernel
theorem gram_check64 : gramGain 64 64191 := by decide +kernel
theorem gram_check96 : gramGain 96 155213 := by decide +kernel
theorem gram_check128 : gramGain 128 289535 := by decide +kernel
theorem gram_check192 : gramGain 192 694584 := by decide +kernel
theorem gram_check256 : gramGain 256 1289217 := by decide +kernel
theorem gram_check384 : gramGain 384 3073253 := by decide +kernel
theorem gram_check512 : gramGain 512 5681161 := by decide +kernel

def extra0 : ℚ := (321853747/50000)
theorem penalty_check0 : penaltyValid 32 13999 stats0 extra0 := by decide +kernel

def extra1 : ℚ := (361544207/100000)
theorem penalty_check1 : penaltyValid 24 7396 stats1 extra1 := by decide +kernel

def extra2 : ℚ := (179627987/100000)
theorem penalty_check2 : penaltyValid 16 2987 stats2 extra2 := by decide +kernel

def extra3 : ℚ := (85559401/50000)
theorem penalty_check3 : penaltyValid 16 2987 stats3 extra3 := by decide +kernel

def extra4 : ℚ := (13280729/3125)
theorem penalty_check4 : penaltyValid 24 7396 stats4 extra4 := by decide +kernel

def extra5 : ℚ := (777677229/100000)
theorem penalty_check5 : penaltyValid 32 13999 stats5 extra5 := by decide +kernel

def extra6 : ℚ := (36539627/2000)
theorem penalty_check6 : penaltyValid 48 34195 stats6 extra6 := by decide +kernel

def extra7 : ℚ := (425552067/50000)
theorem penalty_check7 : penaltyValid 32 13999 stats7 extra7 := by decide +kernel

def extra8 : ℚ := (960646847/12500)
theorem penalty_check8 : penaltyValid 96 155213 stats8 extra8 := by decide +kernel

def extra9 : ℚ := (902847839/25000)
theorem penalty_check9 : penaltyValid 64 64191 stats9 extra9 := by decide +kernel

def extra10 : ℚ := (453286979/12500)
theorem penalty_check10 : penaltyValid 64 64191 stats10 extra10 := by decide +kernel

def extra11 : ℚ := (15063610989/100000)
theorem penalty_check11 : penaltyValid 128 289535 stats11 extra11 := by decide +kernel

def extra12 : ℚ := (1744262649/20000)
theorem penalty_check12 : penaltyValid 96 155213 stats12 extra12 := by decide +kernel

def extra13 : ℚ := (7901231321/50000)
theorem penalty_check13 : penaltyValid 128 289535 stats13 extra13 := by decide +kernel

def extra14 : ℚ := (18061504621/50000)
theorem penalty_check14 : penaltyValid 192 694584 stats14 extra14 := by decide +kernel

def extra15 : ℚ := (18340662343/50000)
theorem penalty_check15 : penaltyValid 192 694584 stats15 extra15 := by decide +kernel

def extra16 : ℚ := (74934738637/50000)
theorem penalty_check16 : penaltyValid 384 3073253 stats16 extra16 := by decide +kernel

def extra17 : ℚ := (38007652591/100000)
theorem penalty_check17 : penaltyValid 192 694584 stats17 extra17 := by decide +kernel

def extra18 : ℚ := (154777538521/100000)
theorem penalty_check18 : penaltyValid 384 3073253 stats18 extra18 := by decide +kernel

def extra19 : ℚ := (70290024033/100000)
theorem penalty_check19 : penaltyValid 256 1289217 stats19 extra19 := by decide +kernel

def extra20 : ℚ := (2830438677/4000)
theorem penalty_check20 : penaltyValid 256 1289217 stats20 extra20 := by decide +kernel

def extra21 : ℚ := (17859889899/25000)
theorem penalty_check21 : penaltyValid 256 1289217 stats21 extra21 := by decide +kernel

def extra22 : ℚ := (36094521841/50000)
theorem penalty_check22 : penaltyValid 256 1289217 stats22 extra22 := by decide +kernel

def extra23 : ℚ := (82431506389/50000)
theorem penalty_check23 : penaltyValid 384 3073253 stats23 extra23 := by decide +kernel

def extra24 : ℚ := (36790695901/12500)
theorem penalty_check24 : penaltyValid 512 5681161 stats24 extra24 := by decide +kernel

def extra25 : ℚ := (167307529053/100000)
theorem penalty_check25 : penaltyValid 384 3073253 stats25 extra25 := by decide +kernel

def extra26 : ℚ := (83817667049/50000)
theorem penalty_check26 : penaltyValid 384 3073253 stats26 extra26 := by decide +kernel

def extra27 : ℚ := (302489622103/100000)
theorem penalty_check27 : penaltyValid 512 5681161 stats27 extra27 := by decide +kernel

def extra28 : ℚ := (86022790657/50000)
theorem penalty_check28 : penaltyValid 384 3073253 stats28 extra28 := by decide +kernel

def extra29 : ℚ := (61869073193/20000)
theorem penalty_check29 : penaltyValid 512 5681161 stats29 extra29 := by decide +kernel

def extra30 : ℚ := (176085768309/100000)
theorem penalty_check30 : penaltyValid 384 3073253 stats30 extra30 := by decide +kernel

def extra31 : ℚ := (44759549987/100000)
theorem penalty_check31 : penaltyValid 192 694584 stats31 extra31 := by decide +kernel

def extra32 : ℚ := (46150820643/100000)
theorem penalty_check32 : penaltyValid 192 694584 stats32 extra32 := by decide +kernel

def extra33 : ℚ := (11840266957/100000)
theorem penalty_check33 : penaltyValid 96 155213 stats33 extra33 := by decide +kernel

def extra34 : ℚ := (2751475669/50000)
theorem penalty_check34 : penaltyValid 64 64191 stats34 extra34 := by decide +kernel

def extra35 : ℚ := (51450487101/100000)
theorem penalty_check35 : penaltyValid 192 694584 stats35 extra35 := by decide +kernel

def extra36 : ℚ := (24129229909/100000)
theorem penalty_check36 : penaltyValid 128 289535 stats36 extra36 := by decide +kernel

def extra37 : ℚ := (3766384321/100000)
theorem penalty_check37 : penaltyValid 48 34195 stats37 extra37 := by decide +kernel

def extra38 : ℚ := (1865995271/25000)
theorem penalty_check38 : penaltyValid 64 64191 stats38 extra38 := by decide +kernel

def extra39 : ℚ := (1244242487/100000)
theorem penalty_check39 : penaltyValid 24 7396 stats39 extra39 := by decide +kernel

end Dobrowolski.Certificates.Middle
