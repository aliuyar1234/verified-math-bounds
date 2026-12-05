import MartonPFR.ResolvedData.Contexts
import MartonPFR.SharedCatalogData.Proof12
import MartonPFR.SharedCatalogData.Proof13
import MartonPFR.SharedCatalogData.Proof14

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def commonRow1944 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource62 sharedChecked62 ⟨42,by decide +kernel⟩ 1 [(0,-1000000), (1,2288467), (2,-4576934), (447,9702806), (451,-11991273), (539,1000000), (595,-10991273), (628,13279740)]
    (by decide +kernel) (by decide +kernel)

def commonRow1945 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource65 sharedChecked65 ⟨42,by decide +kernel⟩ 1 [(0,-1000000), (1,2288467), (2,-4576934), (426,-11991273), (450,9702806), (541,1000000), (599,-10991273), (632,13279740)]
    (by decide +kernel) (by decide +kernel)

def commonRow1946 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource67 sharedChecked67 ⟨42,by decide +kernel⟩ 1 [(0,-1000000), (1,2288467), (2,-4576934), (453,9702806), (458,-11991273), (542,1000000), (601,-10991273), (636,13279740)]
    (by decide +kernel) (by decide +kernel)

def commonRow1947 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource68 sharedChecked68 ⟨42,by decide +kernel⟩ 1 [(0,-1000000), (1,2288467), (2,-4576934), (252,9702806), (460,-11991273), (543,1000000), (550,-10991273), (638,13279740)]
    (by decide +kernel) (by decide +kernel)

def commonRow1948 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource70 sharedChecked70 ⟨21,by decide +kernel⟩ 1 [(0,-1000000), (1,2549371), (2,-5098742), (9,-11551593), (19,9002222), (130,1000000), (579,13100964), (593,-10551593)]
    (by decide +kernel) (by decide +kernel)

def commonRow1949 : ProvenRow commonContext :=
  commonContext.sharedRow sharedSource71 sharedChecked71 ⟨32,by decide +kernel⟩ 1 [(0,-1000000), (1,3898777), (2,-7797554), (3,7268692), (223,1000000), (445,14066246), (571,-10167469)]
    (by decide +kernel) (by decide +kernel)


end MartonPFR.Certificate.R5Common
