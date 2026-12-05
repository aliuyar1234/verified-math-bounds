import MartonPFR.KLSemantics.Klstep9.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row165 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2283, d2283, d2279, d2279, d2279⟩
def link165 : StageRowLink := ⟨165, 2⟩
theorem rowChecked165 : row165.check inverseTable = true := by decide +kernel
theorem linkChecked165 : link165.check rows columns.size row165.terms = true := by decide +kernel

def row166 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2297, d2297, d2293, d2293, d2293⟩
def link166 : StageRowLink := ⟨166, 2⟩
theorem rowChecked166 : row166.check inverseTable = true := by decide +kernel
theorem linkChecked166 : link166.check rows columns.size row166.terms = true := by decide +kernel

def row167 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2319, d2319, d2312, d2312, d2312⟩
def link167 : StageRowLink := ⟨167, 2⟩
theorem rowChecked167 : row167.check inverseTable = true := by decide +kernel
theorem linkChecked167 : link167.check rows columns.size row167.terms = true := by decide +kernel

def row168 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2329, d2329, d2328, d2328, d2328⟩
def link168 : StageRowLink := ⟨168, 2⟩
theorem rowChecked168 : row168.check inverseTable = true := by decide +kernel
theorem linkChecked168 : link168.check rows columns.size row168.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic.Inverse
