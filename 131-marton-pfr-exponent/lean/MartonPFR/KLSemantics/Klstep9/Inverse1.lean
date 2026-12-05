import MartonPFR.KLSemantics.Klstep9.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row153 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2088, d2088, d2081, d2081, d2081⟩
def link153 : StageRowLink := ⟨153, 2⟩
theorem rowChecked153 : row153.check inverseTable = true := by decide +kernel
theorem linkChecked153 : link153.check rows columns.size row153.terms = true := by decide +kernel

def row154 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2099, d2099, d2098, d2098, d2098⟩
def link154 : StageRowLink := ⟨154, 2⟩
theorem rowChecked154 : row154.check inverseTable = true := by decide +kernel
theorem linkChecked154 : link154.check rows columns.size row154.terms = true := by decide +kernel

def row155 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2117, d2117, d2111, d2111, d2111⟩
def link155 : StageRowLink := ⟨155, 2⟩
theorem rowChecked155 : row155.check inverseTable = true := by decide +kernel
theorem linkChecked155 : link155.check rows columns.size row155.terms = true := by decide +kernel

def row156 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2136, d2136, d2130, d2130, d2130⟩
def link156 : StageRowLink := ⟨156, 2⟩
theorem rowChecked156 : row156.check inverseTable = true := by decide +kernel
theorem linkChecked156 : link156.check rows columns.size row156.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic.Inverse
