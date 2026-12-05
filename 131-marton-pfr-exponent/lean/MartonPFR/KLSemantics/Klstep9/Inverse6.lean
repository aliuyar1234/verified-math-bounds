import MartonPFR.KLSemantics.Klstep9.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row173 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2389, d2389, d2386, d2386, d2386⟩
def link173 : StageRowLink := ⟨173, 2⟩
theorem rowChecked173 : row173.check inverseTable = true := by decide +kernel
theorem linkChecked173 : link173.check rows columns.size row173.terms = true := by decide +kernel

def row174 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2488, d2488, d2486, d2486, d2486⟩
def link174 : StageRowLink := ⟨174, 2⟩
theorem rowChecked174 : row174.check inverseTable = true := by decide +kernel
theorem linkChecked174 : link174.check rows columns.size row174.terms = true := by decide +kernel

def row175 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2505, d2505, d2500, d2500, d2500⟩
def link175 : StageRowLink := ⟨175, 2⟩
theorem rowChecked175 : row175.check inverseTable = true := by decide +kernel
theorem linkChecked175 : link175.check rows columns.size row175.terms = true := by decide +kernel

def row176 : KLInverseWitness := ⟨40006203, 10000000, 1, 1, d2538, d2542, d2515, d2524, d2534⟩
def link176 : StageRowLink := ⟨176, 2⟩
theorem rowChecked176 : row176.check inverseTable = true := by decide +kernel
theorem linkChecked176 : link176.check rows columns.size row176.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic.Inverse
