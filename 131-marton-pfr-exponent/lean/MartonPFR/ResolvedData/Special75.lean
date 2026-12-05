import MartonPFR.CommonCatalogData.Proof33
import MartonPFR.ResolvedData.Contexts
import MartonPFR.SharedCatalogData.Proof10
import MartonPFR.SharedCatalogData.Proof11
import MartonPFR.SharedCatalogData.Proof12
import MartonPFR.SharedCatalogData.Proof19
import MartonPFR.SharedCatalogData.Proof20
import MartonPFR.SharedCatalogData.Proof8
import MartonPFR.SharedCatalogData.Proof9

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def specialRow1800 : ProvenRow specialContext :=
  specialContext.ordinaryRow source165 checked165 ⟨0,by decide +kernel⟩ 1 [(68,2), (69,-1), (155,-1)]
    (by decide +kernel) (by decide +kernel)

def specialRow1801 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource97 sharedChecked97 ⟨0,by decide +kernel⟩ 1 [(1,1), (2,-2), (3,-1), (570,2), (578,-1)]
    (by decide +kernel) (by decide +kernel)

def specialRow1802 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource41 sharedChecked41 ⟨39,by decide +kernel⟩ 1 [(0,-1000000), (1,4653033), (2,-9306066), (26,-11606279), (27,6953246), (462,1000000), (584,15259312), (603,-10606279)]
    (by decide +kernel) (by decide +kernel)

def specialRow1803 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource42 sharedChecked42 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (544,1000000), (557,-11490990), (558,7011734), (587,14970246), (605,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1804 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource43 sharedChecked43 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (446,7011734), (447,-11490990), (545,1000000), (596,14970246), (607,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1805 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource45 sharedChecked45 ⟨39,by decide +kernel⟩ 1 [(0,-1000000), (1,4653033), (2,-9306066), (8,6953246), (427,-11606279), (546,1000000), (575,15259312), (611,-10606279)]
    (by decide +kernel) (by decide +kernel)

def specialRow1806 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource46 sharedChecked46 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (449,7011734), (450,-11490990), (547,1000000), (600,14970246), (613,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1807 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource47 sharedChecked47 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (60,-11490990), (274,7011734), (481,1000000), (592,14970246), (615,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1808 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource48 sharedChecked48 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (452,7011734), (453,-11490990), (548,1000000), (602,14970246), (617,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1809 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource49 sharedChecked49 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (27,-11490990), (62,7011734), (110,1000000), (582,-10490990), (604,14970246)]
    (by decide +kernel) (by decide +kernel)

def specialRow1810 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource50 sharedChecked50 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (459,7011734), (529,1000000), (558,-11490990), (606,14970246), (619,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1811 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource51 sharedChecked51 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (446,-11490990), (448,7011734), (530,1000000), (608,14970246), (621,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1812 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource52 sharedChecked52 ⟨39,by decide +kernel⟩ 1 [(0,-1000000), (1,4653033), (2,-9306066), (105,-11606279), (275,6953246), (396,1000000), (610,15259312), (623,-10606279)]
    (by decide +kernel) (by decide +kernel)

def specialRow1813 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource53 sharedChecked53 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (8,-11490990), (531,1000000), (561,7011734), (612,14970246), (625,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1814 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource54 sharedChecked54 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (449,-11490990), (451,7011734), (532,1000000), (614,14970246), (627,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1815 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource55 sharedChecked55 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (61,7011734), (274,-11490990), (533,1000000), (616,14970246), (629,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1816 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource56 sharedChecked56 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (426,7011734), (452,-11490990), (534,1000000), (618,14970246), (631,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1817 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource57 sharedChecked57 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (4,7011734), (62,-11490990), (535,1000000), (581,14970246), (633,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1818 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource58 sharedChecked58 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (458,7011734), (459,-11490990), (536,1000000), (620,14970246), (635,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1819 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource59 sharedChecked59 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (448,-11490990), (460,7011734), (537,1000000), (622,14970246), (637,-10490990)]
    (by decide +kernel) (by decide +kernel)

def specialRow1820 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource60 sharedChecked60 ⟨39,by decide +kernel⟩ 1 [(0,-1000000), (1,4653033), (2,-9306066), (26,6953246), (275,-11606279), (490,1000000), (585,-10606279), (624,15259312)]
    (by decide +kernel) (by decide +kernel)

def specialRow1821 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource61 sharedChecked61 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (538,1000000), (557,7011734), (561,-11490990), (588,-10490990), (626,14970246)]
    (by decide +kernel) (by decide +kernel)

def specialRow1822 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource62 sharedChecked62 ⟨34,by decide +kernel⟩ 1 [(0,-1000000), (1,4479256), (2,-8958512), (447,7011734), (451,-11490990), (539,1000000), (595,-10490990), (628,14970246)]
    (by decide +kernel) (by decide +kernel)

def specialRow1823 : ProvenRow specialContext :=
  specialContext.sharedRow sharedSource101 sharedChecked101 ⟨17,by decide +kernel⟩ 1 [(0,-1000000), (1,2215266), (2,-4430532), (19,9877578), (461,-12092844), (464,1000000), (593,-11092844), (765,13308110)]
    (by decide +kernel) (by decide +kernel)


end MartonPFR.Certificate.R5Common
