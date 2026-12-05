import MartonPFR.KLSemantics.Klstep9.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row169 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2344, d2344, d2339, d2339, d2339⟩
def link169 : StageRowLink := ⟨169, 2⟩
theorem rowChecked169 : row169.check inverseTable = true := by decide +kernel
theorem linkChecked169 : link169.check rows columns.size row169.terms = true := by decide +kernel

def row170 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2347, d2347, d2346, d2346, d2346⟩
def link170 : StageRowLink := ⟨170, 2⟩
theorem rowChecked170 : row170.check inverseTable = true := by decide +kernel
theorem linkChecked170 : link170.check rows columns.size row170.terms = true := by decide +kernel

def row171 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2357, d2357, d2356, d2356, d2356⟩
def link171 : StageRowLink := ⟨171, 2⟩
theorem rowChecked171 : row171.check inverseTable = true := by decide +kernel
theorem linkChecked171 : link171.check rows columns.size row171.terms = true := by decide +kernel

def row172 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2372, d2372, d2367, d2367, d2367⟩
def link172 : StageRowLink := ⟨172, 2⟩
theorem rowChecked172 : row172.check inverseTable = true := by decide +kernel
theorem linkChecked172 : link172.check rows columns.size row172.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic.Inverse
