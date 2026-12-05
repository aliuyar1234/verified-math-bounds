import MartonPFR.R5Results.Tables
import MartonPFR.CommonCatalogData.Outer

open Convexity

namespace MartonPFR.Certificate.Outer.R5

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5Common R5KL

def resultCap : KLCap := improvedTargets.diagonal
theorem bounded {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ)
    (lic : DiagramLicenses τ R5KL.commonTargets.diagonal.value R5KL.commonTargets.general.value curves.common)
    (P : StdSimplex ℝ G) :
    minimumCost τ ≤ τ P + τ P + resultCap.value*ruzsaDistance P P := by
  let s := twoSources P P
  let other := fun _ : Nat => minimumCost τ-2*s.baseline τ
  let x := ordinaryValue s τ meanings other
  have val := ordinaryValue_models s τ meanings other
  have obj : x 0 = minimumCost τ-2*s.baseline τ := by
    have he : meanings[0]?=some .other := by rw [meanings_eq_fast]; decide +kernel
    simp [x,ordinaryValue,other,he]
  have he : meanings[3]?=some (.entropy 2 0 #[3]) := by rw [meanings_eq_fast]; decide +kernel
  have charge : x 3=ruzsaDistance P P := (val.entropy he).trans (same_primary P τ)
  have H := assembled s τ ha x val obj lic
  have L := pair_consequence ordinaryStage.replay.target 42608746170543137708934643816571856327090007016408063432029123778649894142119257315853605619882086058327093746417241839020616481846467035768084021556728724540098969743593646229267895226494620251554934212942767398593541652803936804327223333887298864412436848455166374294587303255885913408888654953588343470491220162146192488057172157518667743106423307186343845768113290530961485842581068578964414095522797807748243136130166491770039967518552738541033894615332375669874069511087500 171744525275894985865360555816557993002990562262878502627758131977350515922392549801667298335067801869645864347163496906087107389029832994294119699209208958026664140460403963402528768434895238324692488262851733057756737864669883566478094062320749117135608148103152402844355168713428301106070403521199766722275068249755796794988058945526501110444153522444726737878429970963353045061175948052176006735436284207556319127998704763892885481088588836870353136688996558207342535452662377 3 resultCap (by decide +kernel)
    (by decide +kernel) (charge ▸ ruzsaDistance_nonneg _ _) H
  rw [obj,charge,two_baseline] at L
  linarith only [L]

end MartonPFR.Certificate.Outer.R5
