import MartonPFR.KLSemantics.Klstep9.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row161 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2215, d2215, d2211, d2211, d2211⟩
def link161 : StageRowLink := ⟨161, 2⟩
theorem rowChecked161 : row161.check inverseTable = true := by decide +kernel
theorem linkChecked161 : link161.check rows columns.size row161.terms = true := by decide +kernel

def row162 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2229, d2229, d2225, d2225, d2225⟩
def link162 : StageRowLink := ⟨162, 2⟩
theorem rowChecked162 : row162.check inverseTable = true := by decide +kernel
theorem linkChecked162 : link162.check rows columns.size row162.terms = true := by decide +kernel

def row163 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2244, d2244, d2239, d2239, d2239⟩
def link163 : StageRowLink := ⟨163, 2⟩
theorem rowChecked163 : row163.check inverseTable = true := by decide +kernel
theorem linkChecked163 : link163.check rows columns.size row163.terms = true := by decide +kernel

def row164 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2269, d2269, d2261, d2261, d2261⟩
def link164 : StageRowLink := ⟨164, 2⟩
theorem rowChecked164 : row164.check inverseTable = true := by decide +kernel
theorem linkChecked164 : link164.check rows columns.size row164.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic.Inverse
