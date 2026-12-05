import MartonPFR.KLSemantics.Klstep28.Cycle0
import MartonPFR.KLSemantics.Klstep28.Cycle1
import MartonPFR.KLSemantics.Klstep28.Cycle2
import MartonPFR.KLSemantics.Klstep28.Cycle3
import MartonPFR.KLSemantics.Klstep28.Cycle4
import MartonPFR.KLSemantics.Klstep28.Cycle5
import MartonPFR.KLSemantics.Klstep28.Cycle6
import MartonPFR.KLSemantics.Klstep28.Cycle7

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cyclicEntries : Array (StageRowLink × KLCyclicWitness) := #[(link228, cycle228), (link229, cycle229), (link230, cycle230), (link231, cycle231), (link232, cycle232), (link233, cycle233), (link234, cycle234), (link235, cycle235), (link236, cycle236), (link237, cycle237), (link238, cycle238), (link239, cycle239), (link240, cycle240), (link241, cycle241), (link242, cycle242), (link243, cycle243), (link244, cycle244), (link245, cycle245), (link246, cycle246), (link247, cycle247), (link248, cycle248), (link249, cycle249), (link250, cycle250), (link251, cycle251), (link252, cycle252), (link253, cycle253), (link254, cycle254), (link255, cycle255), (link256, cycle256), (link257, cycle257), (link258, cycle258), (link259, cycle259), (link260, cycle260), (link261, cycle261), (link262, cycle262), (link263, cycle263), (link264, cycle264), (link265, cycle265), (link266, cycle266), (link267, cycle267), (link268, cycle268), (link269, cycle269), (link270, cycle270), (link271, cycle271)]

theorem cyclicEntries_checked (j : Fin cyclicEntries.size) :
    cyclicEntries[j].2.check cycleTable = true ∧
    cyclicEntries[j].1.check rows columns.size cyclicEntries[j].2.terms = true := by
  obtain ⟨j,hj⟩ := j
  change j < 44 at hj
  interval_cases j
  · exact ⟨cycleChecked228,linkChecked228⟩
  · exact ⟨cycleChecked229,linkChecked229⟩
  · exact ⟨cycleChecked230,linkChecked230⟩
  · exact ⟨cycleChecked231,linkChecked231⟩
  · exact ⟨cycleChecked232,linkChecked232⟩
  · exact ⟨cycleChecked233,linkChecked233⟩
  · exact ⟨cycleChecked234,linkChecked234⟩
  · exact ⟨cycleChecked235,linkChecked235⟩
  · exact ⟨cycleChecked236,linkChecked236⟩
  · exact ⟨cycleChecked237,linkChecked237⟩
  · exact ⟨cycleChecked238,linkChecked238⟩
  · exact ⟨cycleChecked239,linkChecked239⟩
  · exact ⟨cycleChecked240,linkChecked240⟩
  · exact ⟨cycleChecked241,linkChecked241⟩
  · exact ⟨cycleChecked242,linkChecked242⟩
  · exact ⟨cycleChecked243,linkChecked243⟩
  · exact ⟨cycleChecked244,linkChecked244⟩
  · exact ⟨cycleChecked245,linkChecked245⟩
  · exact ⟨cycleChecked246,linkChecked246⟩
  · exact ⟨cycleChecked247,linkChecked247⟩
  · exact ⟨cycleChecked248,linkChecked248⟩
  · exact ⟨cycleChecked249,linkChecked249⟩
  · exact ⟨cycleChecked250,linkChecked250⟩
  · exact ⟨cycleChecked251,linkChecked251⟩
  · exact ⟨cycleChecked252,linkChecked252⟩
  · exact ⟨cycleChecked253,linkChecked253⟩
  · exact ⟨cycleChecked254,linkChecked254⟩
  · exact ⟨cycleChecked255,linkChecked255⟩
  · exact ⟨cycleChecked256,linkChecked256⟩
  · exact ⟨cycleChecked257,linkChecked257⟩
  · exact ⟨cycleChecked258,linkChecked258⟩
  · exact ⟨cycleChecked259,linkChecked259⟩
  · exact ⟨cycleChecked260,linkChecked260⟩
  · exact ⟨cycleChecked261,linkChecked261⟩
  · exact ⟨cycleChecked262,linkChecked262⟩
  · exact ⟨cycleChecked263,linkChecked263⟩
  · exact ⟨cycleChecked264,linkChecked264⟩
  · exact ⟨cycleChecked265,linkChecked265⟩
  · exact ⟨cycleChecked266,linkChecked266⟩
  · exact ⟨cycleChecked267,linkChecked267⟩
  · exact ⟨cycleChecked268,linkChecked268⟩
  · exact ⟨cycleChecked269,linkChecked269⟩
  · exact ⟨cycleChecked270,linkChecked270⟩
  · exact ⟨cycleChecked271,linkChecked271⟩

theorem cyclicRow_nonnegative {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (P : StdSimplex ℝ G) (j : Fin cyclicEntries.size)
    (h : KLCyclicLicense P (cyclicEntries[j].2.a / (cyclicEntries[j].2.den : ℝ))
      (cyclicEntries[j].2.b / (cyclicEntries[j].2.den : ℝ))) :
    0 ≤ evaluate columns (fun k => EntropyView.meaning table P k) cyclicEntries[j].1.index := by
  obtain ⟨hw,hl⟩ := cyclicEntries_checked j
  have H := cyclicEntries[j].1.holds rowsChecked hl _ (cyclicEntries[j].2.sound cycleTable hw P h)
  have val (k : Fin columns.size) : EntropyView.meaning cycleTable P k = EntropyView.meaning table P k := by
    simp only [EntropyView.meaning,cycle_agrees k]
  simpa only [val] using H

end MartonPFR.Certificate.Klstep28.Semantic
