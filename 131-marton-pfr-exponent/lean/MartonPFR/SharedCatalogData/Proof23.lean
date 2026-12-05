import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource115 : SharedSource := .rule 7 (.revcond ⟨#[94,62,1], #[96,1], 128, 62, #[[0,1],[2]], [1]⟩ d12588 d12590 d12592 d12594)
theorem sharedChecked115 : sharedSource115.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource116 : SharedSource := .rule 27 (.revcond ⟨#[167772158,100663296,1], #[268435454,1], 134217728, 0, #[[0,1],[2]], []⟩ d12606 d12611 d12614 d12616)
theorem sharedChecked116 : sharedSource116.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource117 : SharedSource := .rule 2 (.sub ⟨#[4,2], #[5,3], #[6], #[4,2,1], #[[0,1]], #[[0,1]], #[[0],[1],[0]], #[[],[],[0]]⟩ d11821 d12310 d12308 d12314)
theorem sharedChecked117 : sharedSource117.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource118 : SharedSource := .rule 18 (.cond ⟨#[393214,131072,1], #[524286,1], 262144, 0, #[[0,1],[2]], []⟩ d12627 d12634)
theorem sharedChecked118 : sharedSource118.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
