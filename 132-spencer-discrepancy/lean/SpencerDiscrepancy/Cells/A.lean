import SpencerDiscrepancy.Cells.A.Block000
import SpencerDiscrepancy.Cells.A.Block001
import SpencerDiscrepancy.Cells.A.Block002
import SpencerDiscrepancy.Cells.A.Block003
import SpencerDiscrepancy.Cells.A.Block004
import SpencerDiscrepancy.Cells.A.Block005
import SpencerDiscrepancy.Cells.A.Block006
import SpencerDiscrepancy.Cells.A.Block007
import SpencerDiscrepancy.Cells.A.Block008
import SpencerDiscrepancy.Cells.A.Block009
import SpencerDiscrepancy.Cells.A.Block010
import SpencerDiscrepancy.Cells.A.Block011
import SpencerDiscrepancy.Cells.A.Block012
import SpencerDiscrepancy.Cells.A.Block013
import SpencerDiscrepancy.Cells.A.Block014
import SpencerDiscrepancy.Cells.A.Block015
import SpencerDiscrepancy.Cells.A.Block016
import SpencerDiscrepancy.Cells.A.Block017
import SpencerDiscrepancy.Cells.A.Block018
import SpencerDiscrepancy.Cells.A.Block019
import SpencerDiscrepancy.Cells.A.Block020
import SpencerDiscrepancy.Cells.A.Block021
import SpencerDiscrepancy.Cells.A.Block022
import SpencerDiscrepancy.Cells.A.Block023
import SpencerDiscrepancy.Cells.A.Block024
import SpencerDiscrepancy.Cells.A.Block025
import SpencerDiscrepancy.Cells.A.Block026
import SpencerDiscrepancy.Cells.A.Block027
import SpencerDiscrepancy.Cells.A.Block028
import SpencerDiscrepancy.Cells.A.Block029
import SpencerDiscrepancy.Cells.A.Block030
import SpencerDiscrepancy.Cells.A.Block031
import SpencerDiscrepancy.Cells.A.Block032
import SpencerDiscrepancy.Cells.A.Block033
import SpencerDiscrepancy.Cells.A.Block034
import SpencerDiscrepancy.Cells.A.Block035
import SpencerDiscrepancy.Cells.A.Block036
import SpencerDiscrepancy.Cells.A.Block037
import SpencerDiscrepancy.Cells.A.Block038
import SpencerDiscrepancy.Cells.A.Block039
import SpencerDiscrepancy.Cells.A.Block040
import SpencerDiscrepancy.Cells.A.Block041
import SpencerDiscrepancy.Cells.A.Block042
import SpencerDiscrepancy.Cells.A.Block043
import SpencerDiscrepancy.Cells.A.Block044
import SpencerDiscrepancy.Cells.A.Block045
import SpencerDiscrepancy.Cells.A.Block046
import SpencerDiscrepancy.Cells.A.Block047
import SpencerDiscrepancy.Cells.A.Block048
import SpencerDiscrepancy.Cells.A.Block049
import SpencerDiscrepancy.Cells.A.Block050
import SpencerDiscrepancy.Cells.A.Block051
import SpencerDiscrepancy.Cells.A.Block052
import SpencerDiscrepancy.Cells.A.Block053
import SpencerDiscrepancy.Cells.A.Block054
import SpencerDiscrepancy.Cells.A.Block055
import SpencerDiscrepancy.Cells.A.Block056
import SpencerDiscrepancy.Cells.A.Block057
import SpencerDiscrepancy.Cells.A.Block058
import SpencerDiscrepancy.Cells.A.Block059
import SpencerDiscrepancy.Cells.A.Block060
import SpencerDiscrepancy.Cells.A.Block061
import SpencerDiscrepancy.Cells.A.Block062
import SpencerDiscrepancy.Cells.A.Block063
import SpencerDiscrepancy.Cells.A.Block064
import SpencerDiscrepancy.Cells.A.Block065
import SpencerDiscrepancy.Cells.A.Block066
import SpencerDiscrepancy.Cells.A.Block067
import SpencerDiscrepancy.Cells.A.Block068
import SpencerDiscrepancy.Cells.A.Block069

/-! Connected chain of all 8875 quadratic cells for branch A. -/

namespace SpencerDiscrepancy.Cells.A

def steps : List Step := ((((((Block000.steps ++ Block001.steps) ++ (Block002.steps ++ Block003.steps)) ++ ((Block004.steps ++ Block005.steps) ++ (Block006.steps ++ Block007.steps))) ++ (((Block008.steps ++ Block009.steps) ++ (Block010.steps ++ Block011.steps)) ++ ((Block012.steps ++ Block013.steps) ++ (Block014.steps ++ (Block015.steps ++ Block016.steps))))) ++ ((((Block017.steps ++ Block018.steps) ++ (Block019.steps ++ Block020.steps)) ++ ((Block021.steps ++ Block022.steps) ++ (Block023.steps ++ (Block024.steps ++ Block025.steps)))) ++ (((Block026.steps ++ Block027.steps) ++ (Block028.steps ++ Block029.steps)) ++ ((Block030.steps ++ Block031.steps) ++ (Block032.steps ++ (Block033.steps ++ Block034.steps)))))) ++ (((((Block035.steps ++ Block036.steps) ++ (Block037.steps ++ Block038.steps)) ++ ((Block039.steps ++ Block040.steps) ++ (Block041.steps ++ Block042.steps))) ++ (((Block043.steps ++ Block044.steps) ++ (Block045.steps ++ Block046.steps)) ++ ((Block047.steps ++ Block048.steps) ++ (Block049.steps ++ (Block050.steps ++ Block051.steps))))) ++ ((((Block052.steps ++ Block053.steps) ++ (Block054.steps ++ Block055.steps)) ++ ((Block056.steps ++ Block057.steps) ++ (Block058.steps ++ (Block059.steps ++ Block060.steps)))) ++ (((Block061.steps ++ Block062.steps) ++ (Block063.steps ++ Block064.steps)) ++ ((Block065.steps ++ Block066.steps) ++ (Block067.steps ++ (Block068.steps ++ Block069.steps)))))))

theorem certified : Chain params Block000.start Block069.stop steps :=
  (Chain.append (Chain.append (Chain.append (Chain.append (Chain.append (Chain.append Block000.certified Block001.certified) (Chain.append Block002.certified Block003.certified)) (Chain.append (Chain.append Block004.certified Block005.certified) (Chain.append Block006.certified Block007.certified))) (Chain.append (Chain.append (Chain.append Block008.certified Block009.certified) (Chain.append Block010.certified Block011.certified)) (Chain.append (Chain.append Block012.certified Block013.certified) (Chain.append Block014.certified (Chain.append Block015.certified Block016.certified))))) (Chain.append (Chain.append (Chain.append (Chain.append Block017.certified Block018.certified) (Chain.append Block019.certified Block020.certified)) (Chain.append (Chain.append Block021.certified Block022.certified) (Chain.append Block023.certified (Chain.append Block024.certified Block025.certified)))) (Chain.append (Chain.append (Chain.append Block026.certified Block027.certified) (Chain.append Block028.certified Block029.certified)) (Chain.append (Chain.append Block030.certified Block031.certified) (Chain.append Block032.certified (Chain.append Block033.certified Block034.certified)))))) (Chain.append (Chain.append (Chain.append (Chain.append (Chain.append Block035.certified Block036.certified) (Chain.append Block037.certified Block038.certified)) (Chain.append (Chain.append Block039.certified Block040.certified) (Chain.append Block041.certified Block042.certified))) (Chain.append (Chain.append (Chain.append Block043.certified Block044.certified) (Chain.append Block045.certified Block046.certified)) (Chain.append (Chain.append Block047.certified Block048.certified) (Chain.append Block049.certified (Chain.append Block050.certified Block051.certified))))) (Chain.append (Chain.append (Chain.append (Chain.append Block052.certified Block053.certified) (Chain.append Block054.certified Block055.certified)) (Chain.append (Chain.append Block056.certified Block057.certified) (Chain.append Block058.certified (Chain.append Block059.certified Block060.certified)))) (Chain.append (Chain.append (Chain.append Block061.certified Block062.certified) (Chain.append Block063.certified Block064.certified)) (Chain.append (Chain.append Block065.certified Block066.certified) (Chain.append Block067.certified (Chain.append Block068.certified Block069.certified)))))))

theorem count : steps.length = 8875 := by
  simp only [steps, List.length_append, Block000.count, Block001.count, Block002.count, Block003.count, Block004.count, Block005.count, Block006.count, Block007.count, Block008.count, Block009.count, Block010.count, Block011.count, Block012.count, Block013.count, Block014.count, Block015.count, Block016.count, Block017.count, Block018.count, Block019.count, Block020.count, Block021.count, Block022.count, Block023.count, Block024.count, Block025.count, Block026.count, Block027.count, Block028.count, Block029.count, Block030.count, Block031.count, Block032.count, Block033.count, Block034.count, Block035.count, Block036.count, Block037.count, Block038.count, Block039.count, Block040.count, Block041.count, Block042.count, Block043.count, Block044.count, Block045.count, Block046.count, Block047.count, Block048.count, Block049.count, Block050.count, Block051.count, Block052.count, Block053.count, Block054.count, Block055.count, Block056.count, Block057.count, Block058.count, Block059.count, Block060.count, Block061.count, Block062.count, Block063.count, Block064.count, Block065.count, Block066.count, Block067.count, Block068.count, Block069.count]

end SpencerDiscrepancy.Cells.A
