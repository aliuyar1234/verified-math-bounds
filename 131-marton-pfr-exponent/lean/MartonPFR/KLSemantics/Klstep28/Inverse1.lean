import MartonPFR.KLSemantics.Klstep28.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row162 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2189, d2189, d2182, d2182, d2182⟩
def link162 : StageRowLink := ⟨162, 2⟩
theorem rowChecked162 : row162.check inverseTable = true := by decide +kernel
theorem linkChecked162 : link162.check rows columns.size row162.terms = true := by decide +kernel

def row163 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2200, d2200, d2199, d2199, d2199⟩
def link163 : StageRowLink := ⟨163, 2⟩
theorem rowChecked163 : row163.check inverseTable = true := by decide +kernel
theorem linkChecked163 : link163.check rows columns.size row163.terms = true := by decide +kernel

def row164 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2218, d2218, d2212, d2212, d2212⟩
def link164 : StageRowLink := ⟨164, 2⟩
theorem rowChecked164 : row164.check inverseTable = true := by decide +kernel
theorem linkChecked164 : link164.check rows columns.size row164.terms = true := by decide +kernel

def row165 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2237, d2237, d2231, d2231, d2231⟩
def link165 : StageRowLink := ⟨165, 2⟩
theorem rowChecked165 : row165.check inverseTable = true := by decide +kernel
theorem linkChecked165 : link165.check rows columns.size row165.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic.Inverse
