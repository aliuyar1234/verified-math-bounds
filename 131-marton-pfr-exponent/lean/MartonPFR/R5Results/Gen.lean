import MartonPFR.R5Results.Tables
import MartonPFR.CommonCatalogData.Gen

open Convexity

namespace MartonPFR.Certificate.Gen.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common R5KL

def resultCap : KLCap := (⟨1592400025806363143444182098906465285588764178800648110909995903368768731660410666079104409131159044032293400673602508989494055020976388212818194080127954910159810582924009557111719338833280880668217183981679334666552240138043185617951309,351411408075237750130066209013456632758923626251061331675488258187355649726625291893663031281007055160444035645619381988114165541682135286317733677933963899036932292743724109511465984915209506268086410017813634967522935854177936974337500⟩ : KLCap)
theorem bounded {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ improvedTargets.diagonal.value improvedTargets.general.value curves.common)
    (P Q : StdSimplex ℝ G) :
    minimumCost τ ≤ τ P + τ Q + resultCap.value*ruzsaDistance P Q := by
  let s := twoSources P Q
  let other := fun _ : Nat => minimumCost τ-2*s.baseline τ
  let x := ordinaryValue s τ meanings other
  have val := ordinaryValue_models s τ meanings other
  have obj : x 0 = minimumCost τ-2*s.baseline τ := by
    have he : meanings[0]?=some .other := by rw [meanings_eq_fast]; decide +kernel
    simp [x,ordinaryValue,other,he]
  have he : meanings[279]?=some (.entropy 2 2 #[3]) := by rw [meanings_eq_fast]; decide +kernel
  have charge : x 279=ruzsaDistance P Q := (val.entropy he).trans (two_primary P Q τ)
  have H := assembled s τ ha x val obj lic
  have L := pair_consequence ordinaryStage.replay.target 351411408075237750130066209013456632758923626251061331675488258187355649726625291893663031281007055160444035645619381988114165541682135286317733677933963899036932292743724109511465984915209506268086410017813634967522935854177936974337500 1592400025806363143444182098906465285588764178800648110909995903368768731660410666079104409131159044032293400673602508989494055020976388212818194080127954910159810582924009557111719338833280880668217183981679334666552240138043185617951309 279 resultCap (by decide +kernel)
    (by decide +kernel) (charge ▸ ruzsaDistance_nonneg _ _) H
  rw [obj,charge,two_baseline] at L
  linarith only [L]

end MartonPFR.Certificate.Gen.R5
