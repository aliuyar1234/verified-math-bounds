import AmbidextrousSofa.OtherTables.Batch00
import AmbidextrousSofa.OtherTables.Batch01
import AmbidextrousSofa.OtherTables.Batch02
import AmbidextrousSofa.OtherTables.Batch03
import AmbidextrousSofa.OtherTables.Batch04
import AmbidextrousSofa.OtherTables.Batch05
import AmbidextrousSofa.OtherTables.Batch06
import AmbidextrousSofa.OtherTables.Batch07
import AmbidextrousSofa.OtherTables.Batch08
import AmbidextrousSofa.OtherTables.Batch09
import AmbidextrousSofa.OtherTables.Batch10
import AmbidextrousSofa.OtherTables.Batch11
import AmbidextrousSofa.OtherTables.Batch12
import AmbidextrousSofa.OtherTables.Batch13

namespace AmbidextrousSofa.Radix

def otherGroups : List (List SourceOther) := [Coupling000.entries, Coupling001.entries, Coupling002.entries, Coupling003.entries, Coupling004.entries, Coupling005.entries, Coupling006.entries, Coupling007.entries, Coupling008.entries, Coupling009.entries, Coupling010.entries, Coupling011.entries, Coupling012.entries, Coupling013.entries, Coupling014.entries, Coupling015.entries, Coupling016.entries, Coupling017.entries, Coupling018.entries, Coupling019.entries, Coupling020.entries, Coupling021.entries, Coupling022.entries, Coupling023.entries, Coupling024.entries, Coupling025.entries, Coupling026.entries, Coupling027.entries, Coupling028.entries, Coupling029.entries, Coupling030.entries, Coupling031.entries, Coupling032.entries, Coupling033.entries, Coupling034.entries, Coupling035.entries, Coupling036.entries, Coupling037.entries, Coupling038.entries, Coupling039.entries, Coupling040.entries, Coupling041.entries, Coupling042.entries, Coupling043.entries, Coupling044.entries, Coupling045.entries, Coupling046.entries, Coupling047.entries, Coupling048.entries, Coupling049.entries, Coupling050.entries, Coupling051.entries, Coupling052.entries, Coupling053.entries, Coupling054.entries, Coupling055.entries, Coupling056.entries, Coupling057.entries, Coupling058.entries, Coupling059.entries, Coupling060.entries, Coupling061.entries, Coupling062.entries, Coupling063.entries, Coupling064.entries, Coupling065.entries, Coupling066.entries, Coupling067.entries, Coupling068.entries, Coupling069.entries, Coupling070.entries, Coupling071.entries, Coupling072.entries, Coupling073.entries, Coupling074.entries, Coupling075.entries, Coupling076.entries, Coupling077.entries, Coupling078.entries, Coupling079.entries, Coupling080.entries, Coupling081.entries, Coupling082.entries, Coupling083.entries, Coupling084.entries, Coupling085.entries, Coupling086.entries, Coupling087.entries, Coupling088.entries, Coupling089.entries, Coupling090.entries, Coupling091.entries, Coupling092.entries, Coupling093.entries, Coupling094.entries, Coupling095.entries, Coupling096.entries, Coupling097.entries, Coupling098.entries, Coupling099.entries, Coupling100.entries, Coupling101.entries, Coupling102.entries, Coupling103.entries, Coupling104.entries, Coupling105.entries, Coupling106.entries, Coupling107.entries]

theorem otherGroups_valid : otherGroups.all (fun r => r.all SourceOther.check)=true := by
  simp only [otherGroups,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨Coupling000.valid, Coupling001.valid, Coupling002.valid, Coupling003.valid, Coupling004.valid, Coupling005.valid, Coupling006.valid, Coupling007.valid, Coupling008.valid, Coupling009.valid, Coupling010.valid, Coupling011.valid, Coupling012.valid, Coupling013.valid, Coupling014.valid, Coupling015.valid, Coupling016.valid, Coupling017.valid, Coupling018.valid, Coupling019.valid, Coupling020.valid, Coupling021.valid, Coupling022.valid, Coupling023.valid, Coupling024.valid, Coupling025.valid, Coupling026.valid, Coupling027.valid, Coupling028.valid, Coupling029.valid, Coupling030.valid, Coupling031.valid, Coupling032.valid, Coupling033.valid, Coupling034.valid, Coupling035.valid, Coupling036.valid, Coupling037.valid, Coupling038.valid, Coupling039.valid, Coupling040.valid, Coupling041.valid, Coupling042.valid, Coupling043.valid, Coupling044.valid, Coupling045.valid, Coupling046.valid, Coupling047.valid, Coupling048.valid, Coupling049.valid, Coupling050.valid, Coupling051.valid, Coupling052.valid, Coupling053.valid, Coupling054.valid, Coupling055.valid, Coupling056.valid, Coupling057.valid, Coupling058.valid, Coupling059.valid, Coupling060.valid, Coupling061.valid, Coupling062.valid, Coupling063.valid, Coupling064.valid, Coupling065.valid, Coupling066.valid, Coupling067.valid, Coupling068.valid, Coupling069.valid, Coupling070.valid, Coupling071.valid, Coupling072.valid, Coupling073.valid, Coupling074.valid, Coupling075.valid, Coupling076.valid, Coupling077.valid, Coupling078.valid, Coupling079.valid, Coupling080.valid, Coupling081.valid, Coupling082.valid, Coupling083.valid, Coupling084.valid, Coupling085.valid, Coupling086.valid, Coupling087.valid, Coupling088.valid, Coupling089.valid, Coupling090.valid, Coupling091.valid, Coupling092.valid, Coupling093.valid, Coupling094.valid, Coupling095.valid, Coupling096.valid, Coupling097.valid, Coupling098.valid, Coupling099.valid, Coupling100.valid, Coupling101.valid, Coupling102.valid, Coupling103.valid, Coupling104.valid, Coupling105.valid, Coupling106.valid, Coupling107.valid,True.intro⟩
theorem otherGroups_count : (otherGroups.map List.length).sum=8634 := by decide +kernel

theorem other_rows_from_bodies {S s z} (group : List SourceOther) (t : SourceOther) (hg : group ∈ otherGroups) (ht : t ∈ group) (body : CaseBody S s t.middle t.exit z) :
    (IntegerChecks.rows.get t.row).holds (fun i : Fin (columnCount body t.grid) => 100000*column body t.grid i.val) :=
  t.realized body (List.all_eq_true.mp (List.all_eq_true.mp otherGroups_valid _ hg) _ ht)

end AmbidextrousSofa.Radix
