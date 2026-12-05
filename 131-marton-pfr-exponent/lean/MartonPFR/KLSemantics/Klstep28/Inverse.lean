import MartonPFR.KLSemantics.Klstep28.Inverse0
import MartonPFR.KLSemantics.Klstep28.Inverse1
import MartonPFR.KLSemantics.Klstep28.Inverse2
import MartonPFR.KLSemantics.Klstep28.Inverse3
import MartonPFR.KLSemantics.Klstep28.Inverse4
import MartonPFR.KLSemantics.Klstep28.Inverse5
import MartonPFR.KLSemantics.Klstep28.Inverse6

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def inverseEntries : Array (StageRowLink × KLInverseWitness) := #[(link158, row158), (link159, row159), (link160, row160), (link161, row161), (link162, row162), (link163, row163), (link164, row164), (link165, row165), (link166, row166), (link167, row167), (link168, row168), (link169, row169), (link170, row170), (link171, row171), (link172, row172), (link173, row173), (link174, row174), (link175, row175), (link176, row176), (link177, row177), (link178, row178), (link179, row179), (link180, row180), (link181, row181), (link182, row182), (link183, row183), (link184, row184), (link185, row185)]

def capNumerator : Nat := 7996173
def capDenominator : Nat := 2000000

theorem inverseEntries_checked (j : Fin inverseEntries.size) :
    inverseEntries[j].2.check inverseTable = true ∧
    inverseEntries[j].1.check rows columns.size inverseEntries[j].2.terms = true := by
  obtain ⟨j,hj⟩ := j
  change j < 28 at hj
  interval_cases j
  · exact ⟨rowChecked158,linkChecked158⟩
  · exact ⟨rowChecked159,linkChecked159⟩
  · exact ⟨rowChecked160,linkChecked160⟩
  · exact ⟨rowChecked161,linkChecked161⟩
  · exact ⟨rowChecked162,linkChecked162⟩
  · exact ⟨rowChecked163,linkChecked163⟩
  · exact ⟨rowChecked164,linkChecked164⟩
  · exact ⟨rowChecked165,linkChecked165⟩
  · exact ⟨rowChecked166,linkChecked166⟩
  · exact ⟨rowChecked167,linkChecked167⟩
  · exact ⟨rowChecked168,linkChecked168⟩
  · exact ⟨rowChecked169,linkChecked169⟩
  · exact ⟨rowChecked170,linkChecked170⟩
  · exact ⟨rowChecked171,linkChecked171⟩
  · exact ⟨rowChecked172,linkChecked172⟩
  · exact ⟨rowChecked173,linkChecked173⟩
  · exact ⟨rowChecked174,linkChecked174⟩
  · exact ⟨rowChecked175,linkChecked175⟩
  · exact ⟨rowChecked176,linkChecked176⟩
  · exact ⟨rowChecked177,linkChecked177⟩
  · exact ⟨rowChecked178,linkChecked178⟩
  · exact ⟨rowChecked179,linkChecked179⟩
  · exact ⟨rowChecked180,linkChecked180⟩
  · exact ⟨rowChecked181,linkChecked181⟩
  · exact ⟨rowChecked182,linkChecked182⟩
  · exact ⟨rowChecked183,linkChecked183⟩
  · exact ⟨rowChecked184,linkChecked184⟩
  · exact ⟨rowChecked185,linkChecked185⟩

theorem capsChecked : ∀ j : Fin inverseEntries.size,
    inverseEntries[j].2.numerator = capNumerator ∧ inverseEntries[j].2.denominator = capDenominator := by decide +kernel

theorem inverseRow_nonnegative {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (P : StdSimplex ℝ G) (j : Fin inverseEntries.size)
    (h : UniversalKL (capNumerator/(capDenominator:ℝ))) :
    0 ≤ evaluate columns (fun k => EntropyView.meaning table P k) inverseEntries[j].1.index := by
  obtain ⟨hw,hl⟩ := inverseEntries_checked j
  have lic := h
  rw [← (capsChecked j).1,← (capsChecked j).2] at lic
  have H := inverseEntries[j].1.holds rowsChecked hl _ (inverseEntries[j].2.sound inverseTable hw P lic)
  have val (k : Fin columns.size) : EntropyView.meaning inverseTable P k = EntropyView.meaning table P k := by
    simp only [EntropyView.meaning,inverse_agrees k]
  simpa only [val] using H

end MartonPFR.Certificate.Klstep28.Semantic.Inverse
