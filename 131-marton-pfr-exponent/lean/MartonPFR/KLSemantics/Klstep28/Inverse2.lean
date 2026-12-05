import MartonPFR.KLSemantics.Klstep28.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row166 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2250, d2250, d2247, d2247, d2247⟩
def link166 : StageRowLink := ⟨166, 2⟩
theorem rowChecked166 : row166.check inverseTable = true := by decide +kernel
theorem linkChecked166 : link166.check rows columns.size row166.terms = true := by decide +kernel

def row167 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2263, d2263, d2260, d2260, d2260⟩
def link167 : StageRowLink := ⟨167, 2⟩
theorem rowChecked167 : row167.check inverseTable = true := by decide +kernel
theorem linkChecked167 : link167.check rows columns.size row167.terms = true := by decide +kernel

def row168 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2277, d2277, d2273, d2273, d2273⟩
def link168 : StageRowLink := ⟨168, 2⟩
theorem rowChecked168 : row168.check inverseTable = true := by decide +kernel
theorem linkChecked168 : link168.check rows columns.size row168.terms = true := by decide +kernel

def row169 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2291, d2291, d2287, d2287, d2287⟩
def link169 : StageRowLink := ⟨169, 2⟩
theorem rowChecked169 : row169.check inverseTable = true := by decide +kernel
theorem linkChecked169 : link169.check rows columns.size row169.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic.Inverse
