import AmbidextrousSofa.HingeTables.Batch00
import AmbidextrousSofa.HingeTables.Batch01
import AmbidextrousSofa.HingeTables.Batch02
import AmbidextrousSofa.HingeTables.Batch03
import AmbidextrousSofa.HingeTables.Batch04
import AmbidextrousSofa.HingeTables.Batch05
import AmbidextrousSofa.HingeTables.Batch06
import AmbidextrousSofa.HingeTables.Batch07
import AmbidextrousSofa.HingeTables.Batch08
import AmbidextrousSofa.HingeTables.Batch09
import AmbidextrousSofa.HingeTables.Batch10
import AmbidextrousSofa.HingeTables.Batch11
import AmbidextrousSofa.HingeTables.Batch12
import AmbidextrousSofa.HingeTables.Batch13
import AmbidextrousSofa.HingeTables.Batch14
import AmbidextrousSofa.HingeTables.Batch15

namespace AmbidextrousSofa.Radix

def hingeGroups : List (List SourceHinge) := [Hinge000.entries, Hinge001.entries, Hinge002.entries, Hinge003.entries, Hinge004.entries, Hinge005.entries, Hinge006.entries, Hinge007.entries, Hinge008.entries, Hinge009.entries, Hinge010.entries, Hinge011.entries, Hinge012.entries, Hinge013.entries, Hinge014.entries, Hinge015.entries, Hinge016.entries, Hinge017.entries, Hinge018.entries, Hinge019.entries, Hinge020.entries, Hinge021.entries, Hinge022.entries, Hinge023.entries, Hinge024.entries, Hinge025.entries, Hinge026.entries, Hinge027.entries, Hinge028.entries, Hinge029.entries, Hinge030.entries, Hinge031.entries, Hinge032.entries, Hinge033.entries, Hinge034.entries, Hinge035.entries, Hinge036.entries, Hinge037.entries, Hinge038.entries, Hinge039.entries, Hinge040.entries, Hinge041.entries, Hinge042.entries, Hinge043.entries, Hinge044.entries, Hinge045.entries, Hinge046.entries, Hinge047.entries, Hinge048.entries, Hinge049.entries, Hinge050.entries, Hinge051.entries, Hinge052.entries, Hinge053.entries, Hinge054.entries, Hinge055.entries, Hinge056.entries, Hinge057.entries, Hinge058.entries, Hinge059.entries, Hinge060.entries, Hinge061.entries, Hinge062.entries, Hinge063.entries, Hinge064.entries, Hinge065.entries, Hinge066.entries, Hinge067.entries, Hinge068.entries, Hinge069.entries, Hinge070.entries, Hinge071.entries, Hinge072.entries, Hinge073.entries, Hinge074.entries, Hinge075.entries, Hinge076.entries, Hinge077.entries, Hinge078.entries, Hinge079.entries, Hinge080.entries, Hinge081.entries, Hinge082.entries, Hinge083.entries, Hinge084.entries, Hinge085.entries, Hinge086.entries, Hinge087.entries, Hinge088.entries, Hinge089.entries, Hinge090.entries, Hinge091.entries, Hinge092.entries, Hinge093.entries, Hinge094.entries, Hinge095.entries, Hinge096.entries, Hinge097.entries, Hinge098.entries, Hinge099.entries, Hinge100.entries, Hinge101.entries, Hinge102.entries, Hinge103.entries, Hinge104.entries, Hinge105.entries, Hinge106.entries, Hinge107.entries, Hinge108.entries, Hinge109.entries, Hinge110.entries, Hinge111.entries, Hinge112.entries, Hinge113.entries, Hinge114.entries, Hinge115.entries, Hinge116.entries, Hinge117.entries, Hinge118.entries, Hinge119.entries, Hinge120.entries, Hinge121.entries, Hinge122.entries, Hinge123.entries]

set_option maxRecDepth 16384 in
theorem hingeGroups_valid : hingeGroups.all (fun r => r.all SourceHinge.check)=true := by
  simp only [hingeGroups,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨Hinge000.valid, Hinge001.valid, Hinge002.valid, Hinge003.valid, Hinge004.valid, Hinge005.valid, Hinge006.valid, Hinge007.valid, Hinge008.valid, Hinge009.valid, Hinge010.valid, Hinge011.valid, Hinge012.valid, Hinge013.valid, Hinge014.valid, Hinge015.valid, Hinge016.valid, Hinge017.valid, Hinge018.valid, Hinge019.valid, Hinge020.valid, Hinge021.valid, Hinge022.valid, Hinge023.valid, Hinge024.valid, Hinge025.valid, Hinge026.valid, Hinge027.valid, Hinge028.valid, Hinge029.valid, Hinge030.valid, Hinge031.valid, Hinge032.valid, Hinge033.valid, Hinge034.valid, Hinge035.valid, Hinge036.valid, Hinge037.valid, Hinge038.valid, Hinge039.valid, Hinge040.valid, Hinge041.valid, Hinge042.valid, Hinge043.valid, Hinge044.valid, Hinge045.valid, Hinge046.valid, Hinge047.valid, Hinge048.valid, Hinge049.valid, Hinge050.valid, Hinge051.valid, Hinge052.valid, Hinge053.valid, Hinge054.valid, Hinge055.valid, Hinge056.valid, Hinge057.valid, Hinge058.valid, Hinge059.valid, Hinge060.valid, Hinge061.valid, Hinge062.valid, Hinge063.valid, Hinge064.valid, Hinge065.valid, Hinge066.valid, Hinge067.valid, Hinge068.valid, Hinge069.valid, Hinge070.valid, Hinge071.valid, Hinge072.valid, Hinge073.valid, Hinge074.valid, Hinge075.valid, Hinge076.valid, Hinge077.valid, Hinge078.valid, Hinge079.valid, Hinge080.valid, Hinge081.valid, Hinge082.valid, Hinge083.valid, Hinge084.valid, Hinge085.valid, Hinge086.valid, Hinge087.valid, Hinge088.valid, Hinge089.valid, Hinge090.valid, Hinge091.valid, Hinge092.valid, Hinge093.valid, Hinge094.valid, Hinge095.valid, Hinge096.valid, Hinge097.valid, Hinge098.valid, Hinge099.valid, Hinge100.valid, Hinge101.valid, Hinge102.valid, Hinge103.valid, Hinge104.valid, Hinge105.valid, Hinge106.valid, Hinge107.valid, Hinge108.valid, Hinge109.valid, Hinge110.valid, Hinge111.valid, Hinge112.valid, Hinge113.valid, Hinge114.valid, Hinge115.valid, Hinge116.valid, Hinge117.valid, Hinge118.valid, Hinge119.valid, Hinge120.valid, Hinge121.valid, Hinge122.valid, Hinge123.valid,True.intro⟩
theorem hingeGroups_count : (hingeGroups.map List.length).sum=5943 := by decide +kernel

theorem hinge_rows_from_bodies {S s z} (group : List SourceHinge) (t : SourceHinge) (hg : group ∈ hingeGroups) (ht : t ∈ group) (body : CaseBody S s t.middle t.exit z) (box : t.bracket.contains s z t.middle t.exit t.grid) :
    (IntegerChecks.rows.get t.row).holds (fun i : Fin (columnCount body t.grid) => 100000*column body t.grid i.val) :=
  t.realized body box (List.all_eq_true.mp (List.all_eq_true.mp hingeGroups_valid _ hg) _ ht)

end AmbidextrousSofa.Radix
