import MartonPFR.KLSemantics.Klstep28.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row178 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2446, d2446, d2439, d2439, d2439⟩
def link178 : StageRowLink := ⟨178, 2⟩
theorem rowChecked178 : row178.check inverseTable = true := by decide +kernel
theorem linkChecked178 : link178.check rows columns.size row178.terms = true := by decide +kernel

def row179 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2456, d2456, d2455, d2455, d2455⟩
def link179 : StageRowLink := ⟨179, 2⟩
theorem rowChecked179 : row179.check inverseTable = true := by decide +kernel
theorem linkChecked179 : link179.check rows columns.size row179.terms = true := by decide +kernel

def row180 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2471, d2471, d2466, d2466, d2466⟩
def link180 : StageRowLink := ⟨180, 2⟩
theorem rowChecked180 : row180.check inverseTable = true := by decide +kernel
theorem linkChecked180 : link180.check rows columns.size row180.terms = true := by decide +kernel

def row181 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2478, d2478, d2477, d2477, d2477⟩
def link181 : StageRowLink := ⟨181, 2⟩
theorem rowChecked181 : row181.check inverseTable = true := by decide +kernel
theorem linkChecked181 : link181.check rows columns.size row181.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic.Inverse
