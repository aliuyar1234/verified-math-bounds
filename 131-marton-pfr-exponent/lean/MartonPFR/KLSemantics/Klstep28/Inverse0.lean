import MartonPFR.KLSemantics.Klstep28.InverseData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic.Inverse

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row158 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2129, d2129, d2128, d2128, d2128⟩
def link158 : StageRowLink := ⟨158, 2⟩
theorem rowChecked158 : row158.check inverseTable = true := by decide +kernel
theorem linkChecked158 : link158.check rows columns.size row158.terms = true := by decide +kernel

def row159 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2142, d2142, d2138, d2138, d2138⟩
def link159 : StageRowLink := ⟨159, 2⟩
theorem rowChecked159 : row159.check inverseTable = true := by decide +kernel
theorem linkChecked159 : link159.check rows columns.size row159.terms = true := by decide +kernel

def row160 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2156, d2156, d2152, d2152, d2152⟩
def link160 : StageRowLink := ⟨160, 2⟩
theorem rowChecked160 : row160.check inverseTable = true := by decide +kernel
theorem linkChecked160 : link160.check rows columns.size row160.terms = true := by decide +kernel

def row161 : KLInverseWitness := ⟨7996173, 2000000, 1, 0, d2170, d2170, d2166, d2166, d2166⟩
def link161 : StageRowLink := ⟨161, 2⟩
theorem rowChecked161 : row161.check inverseTable = true := by decide +kernel
theorem linkChecked161 : link161.check rows columns.size row161.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic.Inverse
