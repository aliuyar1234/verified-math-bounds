import MartonPFR.CommonCatalogData.Proof163
import MartonPFR.CommonCatalogData.Proof164
import MartonPFR.CommonCatalogData.Proof165
import MartonPFR.CommonCatalogData.Proof32
import MartonPFR.ResolvedData.Contexts
import MartonPFR.SharedCatalogData.Proof10
import MartonPFR.SharedCatalogData.Proof8
import MartonPFR.SharedCatalogData.Proof9

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def commonRow576 : ProvenRow commonContext :=
  commonContext.ordinaryRow source160 checked160 ⟨0,by decide +kernel⟩ 1 [(3,-1), (11,2), (245,-1)]
    (by decide +kernel) (by decide +kernel)

def commonRow577 : ProvenRow commonContext :=
  commonContext.ordinaryRow source817 checked817 ⟨0,by decide +kernel⟩ 1 [(252,-1), (447,-1), (448,2)]
    (by decide +kernel) (by decide +kernel)

def commonRow578 : ProvenRow commonContext :=
  commonContext.ordinaryRow source818 checked818 ⟨0,by decide +kernel⟩ 1 [(136,-1), (240,-1), (698,2)]
    (by decide +kernel) (by decide +kernel)

def commonRow579 : ProvenRow commonContext :=
  commonContext.ordinaryRow source819 checked819 ⟨0,by decide +kernel⟩ 1 [(3,-1), (55,-1), (149,1)]
    (by decide +kernel) (by decide +kernel)

def commonRow580 : ProvenRow commonContext :=
  commonContext.ordinaryRow source820 checked820 ⟨0,by decide +kernel⟩ 1 [(38,1), (47,-1), (695,-1), (699,1)]
    (by decide +kernel) (by decide +kernel)

def commonRow581 : ProvenRow commonContext :=
  commonContext.ordinaryRow source821 checked821 ⟨0,by decide +kernel⟩ 1 [(8,-1), (60,-1), (61,2)]
    (by decide +kernel) (by decide +kernel)

def commonRow582 : ProvenRow commonContext :=
  commonContext.ordinaryRow source822 checked822 ⟨0,by decide +kernel⟩ 1 [(8,-1), (61,-1), (427,2)]
    (by decide +kernel) (by decide +kernel)

def commonRow583 : ProvenRow commonContext :=
  commonContext.ordinaryRow source823 checked823 ⟨0,by decide +kernel⟩ 1 [(3,-1), (11,-1), (114,1)]
    (by decide +kernel) (by decide +kernel)

def commonRow584 : ProvenRow commonContext :=
  commonContext.ordinaryRow source824 checked824 ⟨0,by decide +kernel⟩ 1 [(84,-1), (139,-1), (171,2)]
    (by decide +kernel) (by decide +kernel)

def commonRow585 : ProvenRow commonContext :=
  commonContext.ordinaryRow source825 checked825 ⟨0,by decide +kernel⟩ 1 [(0,-400000), (3,-2012334), (19,-2012334), (455,-1212334), (692,400000), (696,1612334)]
    (by decide +kernel) (by decide +kernel)

def commonRow586 : ProvenRow commonContext :=
  commonContext.ordinaryRow source826 checked826 ⟨0,by decide +kernel⟩ 1 [(0,-1600000), (18,-4024668), (22,-4024668), (29,800000), (30,-2424668), (44,-2424668), (91,800000), (101,1612334), (240,1612334), (697,3224668)]
    (by decide +kernel) (by decide +kernel)

def commonRow587 : ProvenRow commonContext :=
  commonContext.ordinaryRow source827 checked827 ⟨0,by decide +kernel⟩ 1 [(0,-1600000), (22,-6449336), (44,-2424668), (91,800000), (101,1612334), (111,-4024668), (143,800000), (256,1612334), (693,3224668)]
    (by decide +kernel) (by decide +kernel)

def commonRow588 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource41 sharedChecked41 ⟨2,by decide +kernel⟩ 1 [(0,-1000000), (1,1179373), (2,-2358746), (26,-41419631), (27,40240258), (462,1000000), (584,41599004), (603,-40419631)]
    (by decide +kernel) (by decide +kernel)

def commonRow589 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource42 sharedChecked42 ⟨2,by decide +kernel⟩ 1 [(0,-1000000), (1,1179373), (2,-2358746), (544,1000000), (557,-41419631), (558,40240258), (587,41599004), (605,-40419631)]
    (by decide +kernel) (by decide +kernel)

def commonRow590 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource43 sharedChecked43 ⟨2,by decide +kernel⟩ 1 [(0,-1000000), (1,1179373), (2,-2358746), (446,40240258), (447,-41419631), (545,1000000), (596,41599004), (607,-40419631)]
    (by decide +kernel) (by decide +kernel)

def commonRow591 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource44 sharedChecked44 ⟨2,by decide +kernel⟩ 1 [(0,-1000000), (1,1179373), (2,-2358746), (5,-41419631), (105,40240258), (224,1000000), (598,41599004), (609,-40419631)]
    (by decide +kernel) (by decide +kernel)

def commonRow592 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource45 sharedChecked45 ⟨2,by decide +kernel⟩ 1 [(0,-1000000), (1,1179373), (2,-2358746), (8,40240258), (427,-41419631), (546,1000000), (575,41599004), (611,-40419631)]
    (by decide +kernel) (by decide +kernel)

def commonRow593 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource46 sharedChecked46 ⟨2,by decide +kernel⟩ 1 [(0,-1000000), (1,1179373), (2,-2358746), (449,40240258), (450,-41419631), (547,1000000), (600,41599004), (613,-40419631)]
    (by decide +kernel) (by decide +kernel)

def commonRow594 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource47 sharedChecked47 ⟨2,by decide +kernel⟩ 1 [(0,-1000000), (1,1179373), (2,-2358746), (60,-41419631), (274,40240258), (481,1000000), (592,41599004), (615,-40419631)]
    (by decide +kernel) (by decide +kernel)

def commonRow595 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource48 sharedChecked48 ⟨2,by decide +kernel⟩ 1 [(0,-1000000), (1,1179373), (2,-2358746), (452,40240258), (453,-41419631), (548,1000000), (602,41599004), (617,-40419631)]
    (by decide +kernel) (by decide +kernel)

def commonRow596 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource49 sharedChecked49 ⟨2,by decide +kernel⟩ 1 [(0,-1000000), (1,1179373), (2,-2358746), (27,-41419631), (62,40240258), (110,1000000), (582,-40419631), (604,41599004)]
    (by decide +kernel) (by decide +kernel)

def commonRow597 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource50 sharedChecked50 ⟨2,by decide +kernel⟩ 1 [(0,-1000000), (1,1179373), (2,-2358746), (459,40240258), (529,1000000), (558,-41419631), (606,41599004), (619,-40419631)]
    (by decide +kernel) (by decide +kernel)

def commonRow598 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource51 sharedChecked51 ⟨2,by decide +kernel⟩ 1 [(0,-1000000), (1,1179373), (2,-2358746), (446,-41419631), (448,40240258), (530,1000000), (608,41599004), (621,-40419631)]
    (by decide +kernel) (by decide +kernel)

def commonRow599 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource52 sharedChecked52 ⟨2,by decide +kernel⟩ 1 [(0,-1000000), (1,1179373), (2,-2358746), (105,-41419631), (275,40240258), (396,1000000), (610,41599004), (623,-40419631)]
    (by decide +kernel) (by decide +kernel)


end MartonPFR.Certificate.R5Common
