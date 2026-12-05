import MartonPFR.KLSemantics.Klstep9.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row149 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2028, d2028, d2027, d2027, d2027⟩
def link149 : StageRowLink := ⟨149, 2⟩
theorem rowChecked149 : row149.check inverseTable = true := by decide +kernel
theorem linkChecked149 : link149.check rows columns.size row149.terms = true := by decide +kernel

def row150 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2041, d2041, d2037, d2037, d2037⟩
def link150 : StageRowLink := ⟨150, 2⟩
theorem rowChecked150 : row150.check inverseTable = true := by decide +kernel
theorem linkChecked150 : link150.check rows columns.size row150.terms = true := by decide +kernel

def row151 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2055, d2055, d2051, d2051, d2051⟩
def link151 : StageRowLink := ⟨151, 2⟩
theorem rowChecked151 : row151.check inverseTable = true := by decide +kernel
theorem linkChecked151 : link151.check rows columns.size row151.terms = true := by decide +kernel

def row152 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2069, d2069, d2065, d2065, d2065⟩
def link152 : StageRowLink := ⟨152, 2⟩
theorem rowChecked152 : row152.check inverseTable = true := by decide +kernel
theorem linkChecked152 : link152.check rows columns.size row152.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic.Inverse
