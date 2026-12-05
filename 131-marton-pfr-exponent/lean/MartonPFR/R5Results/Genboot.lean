import MartonPFR.R5Results.Tables
import MartonPFR.CommonCatalogData.Genboot

open Convexity

namespace MartonPFR.Certificate.Genboot.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common R5KL

def resultCap : KLCap := improvedTargets.general
theorem bounded {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ R5KL.commonTargets.diagonal.value R5KL.commonTargets.general.value curves.common)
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
  have L := pair_consequence ordinaryStage.replay.target 607467308361435547288947981220490153890342437646088794139521125048525475653493885508888957345999003710687861342836393557015694790349219735490798859824043907229557161902956212544795986063700363207710791613912912974777493412542637782500 2752744624480683379182589677037306098580763312604309997165680438694054097012493185797473349312207302302153394204136301385182952277236074801884003503049106235998477651704909095597644302725019288855791369844475559408794170222884258405179 279 resultCap (by decide +kernel)
    (by decide +kernel) (charge ▸ ruzsaDistance_nonneg _ _) H
  rw [obj,charge,two_baseline] at L
  linarith only [L]

end MartonPFR.Certificate.Genboot.R5
