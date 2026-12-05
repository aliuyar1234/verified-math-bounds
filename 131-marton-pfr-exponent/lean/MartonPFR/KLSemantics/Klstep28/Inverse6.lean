import MartonPFR.KLSemantics.Klstep28.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row182 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2488, d2488, d2487, d2487, d2487⟩
def link182 : StageRowLink := ⟨182, 2⟩
theorem rowChecked182 : row182.check inverseTable = true := by decide +kernel
theorem linkChecked182 : link182.check rows columns.size row182.terms = true := by decide +kernel

def row183 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2503, d2503, d2498, d2498, d2498⟩
def link183 : StageRowLink := ⟨183, 2⟩
theorem rowChecked183 : row183.check inverseTable = true := by decide +kernel
theorem linkChecked183 : link183.check rows columns.size row183.terms = true := by decide +kernel

def row184 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2602, d2602, d2600, d2600, d2600⟩
def link184 : StageRowLink := ⟨184, 2⟩
theorem rowChecked184 : row184.check inverseTable = true := by decide +kernel
theorem linkChecked184 : link184.check rows columns.size row184.terms = true := by decide +kernel

def row185 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2619, d2619, d2614, d2614, d2614⟩
def link185 : StageRowLink := ⟨185, 2⟩
theorem rowChecked185 : row185.check inverseTable = true := by decide +kernel
theorem linkChecked185 : link185.check rows columns.size row185.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic.Inverse
