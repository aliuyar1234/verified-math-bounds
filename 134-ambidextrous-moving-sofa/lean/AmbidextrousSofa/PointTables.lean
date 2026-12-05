import AmbidextrousSofa.PointTables.Batch00
import AmbidextrousSofa.PointTables.Batch01
import AmbidextrousSofa.PointTables.Batch02
import AmbidextrousSofa.PointTables.Batch03
import AmbidextrousSofa.PointTables.Batch04
import AmbidextrousSofa.PointTables.Batch05
import AmbidextrousSofa.PointTables.Batch06
import AmbidextrousSofa.PointTables.Batch07
import AmbidextrousSofa.PointTables.Batch08
import AmbidextrousSofa.PointTables.Batch09
import AmbidextrousSofa.PointTables.Batch10
import AmbidextrousSofa.PointTables.Batch11
import AmbidextrousSofa.PointTables.Batch12

namespace AmbidextrousSofa.Radix

def pointGroups : List (List SourcePoint) := [Chunk000.entries, Chunk001.entries, Chunk002.entries, Chunk003.entries, Chunk004.entries, Chunk005.entries, Chunk006.entries, Chunk007.entries, Chunk008.entries, Chunk009.entries, Chunk010.entries, Chunk011.entries, Chunk012.entries, Chunk013.entries, Chunk014.entries, Chunk015.entries, Chunk016.entries, Chunk017.entries, Chunk018.entries, Chunk019.entries, Chunk020.entries, Chunk021.entries, Chunk022.entries, Chunk023.entries, Chunk024.entries, Chunk025.entries, Chunk026.entries, Chunk027.entries, Chunk028.entries, Chunk029.entries, Chunk030.entries, Chunk031.entries, Chunk032.entries, Chunk033.entries, Chunk034.entries, Chunk035.entries, Chunk036.entries, Chunk037.entries, Chunk038.entries, Chunk039.entries, Chunk040.entries, Chunk041.entries, Chunk042.entries, Chunk043.entries, Chunk044.entries, Chunk045.entries, Chunk046.entries, Chunk047.entries, Chunk048.entries, Chunk049.entries, Chunk050.entries, Chunk051.entries, Chunk052.entries, Chunk053.entries, Chunk054.entries, Chunk055.entries, Chunk056.entries, Chunk057.entries, Chunk058.entries, Chunk059.entries, Chunk060.entries, Chunk061.entries, Chunk062.entries, Chunk063.entries, Chunk064.entries, Chunk065.entries, Chunk066.entries, Chunk067.entries, Chunk068.entries, Chunk069.entries, Chunk070.entries, Chunk071.entries, Chunk072.entries, Chunk073.entries, Chunk074.entries, Chunk075.entries, Chunk076.entries, Chunk077.entries, Chunk078.entries, Chunk079.entries, Chunk080.entries, Chunk081.entries, Chunk082.entries, Chunk083.entries, Chunk084.entries, Chunk085.entries, Chunk086.entries, Chunk087.entries, Chunk088.entries, Chunk089.entries, Chunk090.entries, Chunk091.entries, Chunk092.entries, Chunk093.entries, Chunk094.entries, Chunk095.entries, Chunk096.entries, Chunk097.entries]

theorem pointGroups_valid : pointGroups.all (fun r => r.all SourcePoint.check)=true := by
  simp only [pointGroups,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨Chunk000.valid, Chunk001.valid, Chunk002.valid, Chunk003.valid, Chunk004.valid, Chunk005.valid, Chunk006.valid, Chunk007.valid, Chunk008.valid, Chunk009.valid, Chunk010.valid, Chunk011.valid, Chunk012.valid, Chunk013.valid, Chunk014.valid, Chunk015.valid, Chunk016.valid, Chunk017.valid, Chunk018.valid, Chunk019.valid, Chunk020.valid, Chunk021.valid, Chunk022.valid, Chunk023.valid, Chunk024.valid, Chunk025.valid, Chunk026.valid, Chunk027.valid, Chunk028.valid, Chunk029.valid, Chunk030.valid, Chunk031.valid, Chunk032.valid, Chunk033.valid, Chunk034.valid, Chunk035.valid, Chunk036.valid, Chunk037.valid, Chunk038.valid, Chunk039.valid, Chunk040.valid, Chunk041.valid, Chunk042.valid, Chunk043.valid, Chunk044.valid, Chunk045.valid, Chunk046.valid, Chunk047.valid, Chunk048.valid, Chunk049.valid, Chunk050.valid, Chunk051.valid, Chunk052.valid, Chunk053.valid, Chunk054.valid, Chunk055.valid, Chunk056.valid, Chunk057.valid, Chunk058.valid, Chunk059.valid, Chunk060.valid, Chunk061.valid, Chunk062.valid, Chunk063.valid, Chunk064.valid, Chunk065.valid, Chunk066.valid, Chunk067.valid, Chunk068.valid, Chunk069.valid, Chunk070.valid, Chunk071.valid, Chunk072.valid, Chunk073.valid, Chunk074.valid, Chunk075.valid, Chunk076.valid, Chunk077.valid, Chunk078.valid, Chunk079.valid, Chunk080.valid, Chunk081.valid, Chunk082.valid, Chunk083.valid, Chunk084.valid, Chunk085.valid, Chunk086.valid, Chunk087.valid, Chunk088.valid, Chunk089.valid, Chunk090.valid, Chunk091.valid, Chunk092.valid, Chunk093.valid, Chunk094.valid, Chunk095.valid, Chunk096.valid, Chunk097.valid,True.intro⟩
theorem pointGroups_count : (pointGroups.map List.length).sum=7835 := by decide +kernel

theorem points_from_bodies {S s z} (group : List SourcePoint) (t : SourcePoint) (hg : group ∈ pointGroups) (ht : t ∈ group) (body : CaseBody S s t.middle t.exit z) :
    (IntegerChecks.rows.get t.row).holds (fun i : Fin (columnCount body t.grid) => 100000*column body t.grid i.val) :=
  t.realized body (List.all_eq_true.mp (List.all_eq_true.mp pointGroups_valid _ hg) _ ht)

end AmbidextrousSofa.Radix
