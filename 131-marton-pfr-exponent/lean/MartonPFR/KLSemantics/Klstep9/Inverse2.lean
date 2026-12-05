import MartonPFR.KLSemantics.Klstep9.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row157 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2149, d2149, d2146, d2146, d2146⟩
def link157 : StageRowLink := ⟨157, 2⟩
theorem rowChecked157 : row157.check inverseTable = true := by decide +kernel
theorem linkChecked157 : link157.check rows columns.size row157.terms = true := by decide +kernel

def row158 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2163, d2163, d2159, d2159, d2159⟩
def link158 : StageRowLink := ⟨158, 2⟩
theorem rowChecked158 : row158.check inverseTable = true := by decide +kernel
theorem linkChecked158 : link158.check rows columns.size row158.terms = true := by decide +kernel

def row159 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2177, d2177, d2173, d2173, d2173⟩
def link159 : StageRowLink := ⟨159, 2⟩
theorem rowChecked159 : row159.check inverseTable = true := by decide +kernel
theorem linkChecked159 : link159.check rows columns.size row159.terms = true := by decide +kernel

def row160 : KLInverseWitness := ⟨40006203, 10000000, 1, 0, d2201, d2201, d2195, d2195, d2195⟩
def link160 : StageRowLink := ⟨160, 2⟩
theorem rowChecked160 : row160.check inverseTable = true := by decide +kernel
theorem linkChecked160 : link160.check rows columns.size row160.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic.Inverse
