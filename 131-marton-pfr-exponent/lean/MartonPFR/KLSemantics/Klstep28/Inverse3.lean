import MartonPFR.KLSemantics.Klstep28.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row170 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2315, d2315, d2309, d2309, d2309⟩
def link170 : StageRowLink := ⟨170, 2⟩
theorem rowChecked170 : row170.check inverseTable = true := by decide +kernel
theorem linkChecked170 : link170.check rows columns.size row170.terms = true := by decide +kernel

def row171 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2328, d2328, d2327, d2327, d2327⟩
def link171 : StageRowLink := ⟨171, 2⟩
theorem rowChecked171 : row171.check inverseTable = true := by decide +kernel
theorem linkChecked171 : link171.check rows columns.size row171.terms = true := by decide +kernel

def row172 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2342, d2342, d2338, d2338, d2338⟩
def link172 : StageRowLink := ⟨172, 2⟩
theorem rowChecked172 : row172.check inverseTable = true := by decide +kernel
theorem linkChecked172 : link172.check rows columns.size row172.terms = true := by decide +kernel

def row173 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2356, d2356, d2352, d2352, d2352⟩
def link173 : StageRowLink := ⟨173, 2⟩
theorem rowChecked173 : row173.check inverseTable = true := by decide +kernel
theorem linkChecked173 : link173.check rows columns.size row173.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic.Inverse
