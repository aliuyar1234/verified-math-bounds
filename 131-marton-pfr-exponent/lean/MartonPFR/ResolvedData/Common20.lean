import MartonPFR.CommonCatalogData.Proof120
import MartonPFR.CommonCatalogData.Proof122
import MartonPFR.CommonCatalogData.Proof123
import MartonPFR.CommonCatalogData.Proof35
import MartonPFR.CommonCatalogData.Proof36
import MartonPFR.ResolvedData.Contexts
import MartonPFR.SharedCatalogData.Proof10
import MartonPFR.SharedCatalogData.Proof11
import MartonPFR.SharedCatalogData.Proof2
import MartonPFR.SharedCatalogData.Proof3
import MartonPFR.SharedCatalogData.Proof8
import MartonPFR.SharedCatalogData.Proof9

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def commonRow480 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource14 sharedChecked14 ⟨0,by decide +kernel⟩ 1 [(3,-2), (44,-2), (104,2), (181,1), (528,-1)]
    (by decide +kernel) (by decide +kernel)

def commonRow481 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource16 sharedChecked16 ⟨0,by decide +kernel⟩ 1 [(2,2), (568,-1), (586,1), (587,-2), (588,2)]
    (by decide +kernel) (by decide +kernel)

def commonRow482 : ProvenRow commonContext :=
  commonContext.ordinaryRow source602 checked602 ⟨0,by decide +kernel⟩ 1 [(0,-400000), (102,-2012334), (477,-1212334), (478,1612334), (499,400000)]
    (by decide +kernel) (by decide +kernel)

def commonRow483 : ProvenRow commonContext :=
  commonContext.ordinaryRow source175 checked175 ⟨0,by decide +kernel⟩ 1 [(0,-400000), (9,-2012334), (19,-1212334), (39,1612334), (130,400000)]
    (by decide +kernel) (by decide +kernel)

def commonRow484 : ProvenRow commonContext :=
  commonContext.ordinaryRow source183 checked183 ⟨0,by decide +kernel⟩ 1 [(0,-400000), (12,-1212334), (25,-2012334), (117,400000), (245,1612334)]
    (by decide +kernel) (by decide +kernel)

def commonRow485 : ProvenRow commonContext :=
  commonContext.ordinaryRow source612 checked612 ⟨0,by decide +kernel⟩ 1 [(0,-400000), (102,-1212334), (108,-2012334), (494,1612334), (497,400000)]
    (by decide +kernel) (by decide +kernel)

def commonRow486 : ProvenRow commonContext :=
  commonContext.ordinaryRow source616 checked616 ⟨0,by decide +kernel⟩ 1 [(0,-400000), (3,-2012334), (9,-1212334), (38,1612334), (160,400000)]
    (by decide +kernel) (by decide +kernel)

def commonRow487 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource41 sharedChecked41 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (26,-73187201), (27,72085132), (462,1000000), (584,73289270), (603,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow488 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource42 sharedChecked42 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (544,1000000), (557,-73187201), (558,72085132), (587,73289270), (605,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow489 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource43 sharedChecked43 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (446,72085132), (447,-73187201), (545,1000000), (596,73289270), (607,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow490 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource44 sharedChecked44 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (5,-73187201), (105,72085132), (224,1000000), (598,73289270), (609,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow491 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource45 sharedChecked45 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (8,72085132), (427,-73187201), (546,1000000), (575,73289270), (611,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow492 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource46 sharedChecked46 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (449,72085132), (450,-73187201), (547,1000000), (600,73289270), (613,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow493 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource47 sharedChecked47 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (60,-73187201), (274,72085132), (481,1000000), (592,73289270), (615,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow494 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource48 sharedChecked48 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (452,72085132), (453,-73187201), (548,1000000), (602,73289270), (617,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow495 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource49 sharedChecked49 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (27,-73187201), (62,72085132), (110,1000000), (582,-72187201), (604,73289270)]
    (by decide +kernel) (by decide +kernel)

def commonRow496 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource50 sharedChecked50 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (459,72085132), (529,1000000), (558,-73187201), (606,73289270), (619,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow497 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource51 sharedChecked51 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (446,-73187201), (448,72085132), (530,1000000), (608,73289270), (621,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow498 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource52 sharedChecked52 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (105,-73187201), (275,72085132), (396,1000000), (610,73289270), (623,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow499 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource53 sharedChecked53 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (8,-73187201), (531,1000000), (561,72085132), (612,73289270), (625,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow500 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource54 sharedChecked54 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (449,-73187201), (451,72085132), (532,1000000), (614,73289270), (627,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow501 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource55 sharedChecked55 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (61,72085132), (274,-73187201), (533,1000000), (616,73289270), (629,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow502 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource56 sharedChecked56 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (426,72085132), (452,-73187201), (534,1000000), (618,73289270), (631,-72187201)]
    (by decide +kernel) (by decide +kernel)

def commonRow503 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource57 sharedChecked57 ⟨0,by decide +kernel⟩ 1 [(0,-1000000), (1,1102069), (2,-2204138), (4,72085132), (62,-73187201), (535,1000000), (581,73289270), (633,-72187201)]
    (by decide +kernel) (by decide +kernel)


end MartonPFR.Certificate.R5Common
