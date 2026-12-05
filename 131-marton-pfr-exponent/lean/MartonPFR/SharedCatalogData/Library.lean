import MartonPFR.SharedCatalogData.Proof0
import MartonPFR.SharedCatalogData.Proof1
import MartonPFR.SharedCatalogData.Proof2
import MartonPFR.SharedCatalogData.Proof3
import MartonPFR.SharedCatalogData.Proof4
import MartonPFR.SharedCatalogData.Proof5
import MartonPFR.SharedCatalogData.Proof6
import MartonPFR.SharedCatalogData.Proof7
import MartonPFR.SharedCatalogData.Proof8
import MartonPFR.SharedCatalogData.Proof9
import MartonPFR.SharedCatalogData.Proof10
import MartonPFR.SharedCatalogData.Proof11
import MartonPFR.SharedCatalogData.Proof12
import MartonPFR.SharedCatalogData.Proof13
import MartonPFR.SharedCatalogData.Proof14
import MartonPFR.SharedCatalogData.Proof15
import MartonPFR.SharedCatalogData.Proof16
import MartonPFR.SharedCatalogData.Proof17
import MartonPFR.SharedCatalogData.Proof18
import MartonPFR.SharedCatalogData.Proof19
import MartonPFR.SharedCatalogData.Proof20
import MartonPFR.SharedCatalogData.Proof21
import MartonPFR.SharedCatalogData.Proof22
import MartonPFR.SharedCatalogData.Proof23

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSources : Array SharedSource := #[sharedSource0, sharedSource1, sharedSource2, sharedSource3, sharedSource4, sharedSource5, sharedSource6, sharedSource7, sharedSource8, sharedSource9, sharedSource10, sharedSource11, sharedSource12, sharedSource13, sharedSource14, sharedSource15, sharedSource16, sharedSource17, sharedSource18, sharedSource19, sharedSource20, sharedSource21, sharedSource22, sharedSource23, sharedSource24, sharedSource25, sharedSource26, sharedSource27, sharedSource28, sharedSource29, sharedSource30, sharedSource31, sharedSource32, sharedSource33, sharedSource34, sharedSource35, sharedSource36, sharedSource37, sharedSource38, sharedSource39, sharedSource40, sharedSource41, sharedSource42, sharedSource43, sharedSource44, sharedSource45, sharedSource46, sharedSource47, sharedSource48, sharedSource49, sharedSource50, sharedSource51, sharedSource52, sharedSource53, sharedSource54, sharedSource55, sharedSource56, sharedSource57, sharedSource58, sharedSource59, sharedSource60, sharedSource61, sharedSource62, sharedSource63, sharedSource64, sharedSource65, sharedSource66, sharedSource67, sharedSource68, sharedSource69, sharedSource70, sharedSource71, sharedSource72, sharedSource73, sharedSource74, sharedSource75, sharedSource76, sharedSource77, sharedSource78, sharedSource79, sharedSource80, sharedSource81, sharedSource82, sharedSource83, sharedSource84, sharedSource85, sharedSource86, sharedSource87, sharedSource88, sharedSource89, sharedSource90, sharedSource91, sharedSource92, sharedSource93, sharedSource94, sharedSource95, sharedSource96, sharedSource97, sharedSource98, sharedSource99, sharedSource100, sharedSource101, sharedSource102, sharedSource103, sharedSource104, sharedSource105, sharedSource106, sharedSource107, sharedSource108, sharedSource109, sharedSource110, sharedSource111, sharedSource112, sharedSource113, sharedSource114, sharedSource115, sharedSource116, sharedSource117, sharedSource118]

theorem allSharedChecked (i : Fin sharedSources.size) : sharedSources[i].check meanings sharedMeanings = true := by
  obtain ⟨i,hi⟩ := i
  change i < 119 at hi
  interval_cases i
  · exact sharedChecked0
  · exact sharedChecked1
  · exact sharedChecked2
  · exact sharedChecked3
  · exact sharedChecked4
  · exact sharedChecked5
  · exact sharedChecked6
  · exact sharedChecked7
  · exact sharedChecked8
  · exact sharedChecked9
  · exact sharedChecked10
  · exact sharedChecked11
  · exact sharedChecked12
  · exact sharedChecked13
  · exact sharedChecked14
  · exact sharedChecked15
  · exact sharedChecked16
  · exact sharedChecked17
  · exact sharedChecked18
  · exact sharedChecked19
  · exact sharedChecked20
  · exact sharedChecked21
  · exact sharedChecked22
  · exact sharedChecked23
  · exact sharedChecked24
  · exact sharedChecked25
  · exact sharedChecked26
  · exact sharedChecked27
  · exact sharedChecked28
  · exact sharedChecked29
  · exact sharedChecked30
  · exact sharedChecked31
  · exact sharedChecked32
  · exact sharedChecked33
  · exact sharedChecked34
  · exact sharedChecked35
  · exact sharedChecked36
  · exact sharedChecked37
  · exact sharedChecked38
  · exact sharedChecked39
  · exact sharedChecked40
  · exact sharedChecked41
  · exact sharedChecked42
  · exact sharedChecked43
  · exact sharedChecked44
  · exact sharedChecked45
  · exact sharedChecked46
  · exact sharedChecked47
  · exact sharedChecked48
  · exact sharedChecked49
  · exact sharedChecked50
  · exact sharedChecked51
  · exact sharedChecked52
  · exact sharedChecked53
  · exact sharedChecked54
  · exact sharedChecked55
  · exact sharedChecked56
  · exact sharedChecked57
  · exact sharedChecked58
  · exact sharedChecked59
  · exact sharedChecked60
  · exact sharedChecked61
  · exact sharedChecked62
  · exact sharedChecked63
  · exact sharedChecked64
  · exact sharedChecked65
  · exact sharedChecked66
  · exact sharedChecked67
  · exact sharedChecked68
  · exact sharedChecked69
  · exact sharedChecked70
  · exact sharedChecked71
  · exact sharedChecked72
  · exact sharedChecked73
  · exact sharedChecked74
  · exact sharedChecked75
  · exact sharedChecked76
  · exact sharedChecked77
  · exact sharedChecked78
  · exact sharedChecked79
  · exact sharedChecked80
  · exact sharedChecked81
  · exact sharedChecked82
  · exact sharedChecked83
  · exact sharedChecked84
  · exact sharedChecked85
  · exact sharedChecked86
  · exact sharedChecked87
  · exact sharedChecked88
  · exact sharedChecked89
  · exact sharedChecked90
  · exact sharedChecked91
  · exact sharedChecked92
  · exact sharedChecked93
  · exact sharedChecked94
  · exact sharedChecked95
  · exact sharedChecked96
  · exact sharedChecked97
  · exact sharedChecked98
  · exact sharedChecked99
  · exact sharedChecked100
  · exact sharedChecked101
  · exact sharedChecked102
  · exact sharedChecked103
  · exact sharedChecked104
  · exact sharedChecked105
  · exact sharedChecked106
  · exact sharedChecked107
  · exact sharedChecked108
  · exact sharedChecked109
  · exact sharedChecked110
  · exact sharedChecked111
  · exact sharedChecked112
  · exact sharedChecked113
  · exact sharedChecked114
  · exact sharedChecked115
  · exact sharedChecked116
  · exact sharedChecked117
  · exact sharedChecked118

end MartonPFR.Certificate.R5Common
