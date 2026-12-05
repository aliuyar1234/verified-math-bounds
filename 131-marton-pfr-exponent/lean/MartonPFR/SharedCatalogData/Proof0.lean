import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource0 : SharedSource := .cluster false 443 444 d11821
theorem sharedChecked0 : sharedSource0.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource1 : SharedSource := .cluster true 443 444 d11821
theorem sharedChecked1 : sharedSource1.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource2 : SharedSource := .drop 32 d11822 d1596
theorem sharedChecked2 : sharedSource2.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource3 : SharedSource := .rule 3 (.cond ⟨#[13], #[], 2, 0, #[], []⟩ d11823 d11824)
theorem sharedChecked3 : sharedSource3.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource4 : SharedSource := .rule 16 (.cond ⟨#[2], #[], 131068, 0, #[], []⟩ d11825 d11826)
theorem sharedChecked4 : sharedSource4.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
