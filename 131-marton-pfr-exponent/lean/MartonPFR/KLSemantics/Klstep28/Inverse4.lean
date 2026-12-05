import MartonPFR.KLSemantics.Klstep28.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row174 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2371, d2371, d2366, d2366, d2366⟩
def link174 : StageRowLink := ⟨174, 2⟩
theorem rowChecked174 : row174.check inverseTable = true := by decide +kernel
theorem linkChecked174 : link174.check rows columns.size row174.terms = true := by decide +kernel

def row175 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2396, d2396, d2388, d2388, d2388⟩
def link175 : StageRowLink := ⟨175, 2⟩
theorem rowChecked175 : row175.check inverseTable = true := by decide +kernel
theorem linkChecked175 : link175.check rows columns.size row175.terms = true := by decide +kernel

def row176 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2410, d2410, d2406, d2406, d2406⟩
def link176 : StageRowLink := ⟨176, 2⟩
theorem rowChecked176 : row176.check inverseTable = true := by decide +kernel
theorem linkChecked176 : link176.check rows columns.size row176.terms = true := by decide +kernel

def row177 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2424, d2424, d2420, d2420, d2420⟩
def link177 : StageRowLink := ⟨177, 2⟩
theorem rowChecked177 : row177.check inverseTable = true := by decide +kernel
theorem linkChecked177 : link177.check rows columns.size row177.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic.Inverse
