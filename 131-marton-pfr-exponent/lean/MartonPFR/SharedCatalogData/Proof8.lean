import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource40 : SharedSource := .rule 32 (.sub ⟨#[8589934588], #[2], #[], #[8589934588,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11956 d11957 d11840 d11958)
theorem sharedChecked40 : sharedSource40.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource41 : SharedSource := .rule 9 (.cyclic d11961 d11963 d11965 d11967 d11970 #[[0],[1]] #[[0],[1]])
theorem sharedChecked41 : sharedSource41.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource42 : SharedSource := .rule 19 (.cyclic d11973 d11975 d11977 d11979 d11983 #[[0],[1]] #[[0],[1]])
theorem sharedChecked42 : sharedSource42.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource43 : SharedSource := .rule 29 (.cyclic d11985 d11987 d11989 d11991 d11995 #[[0],[1]] #[[0],[1]])
theorem sharedChecked43 : sharedSource43.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource44 : SharedSource := .rule 6 (.cyclic d11997 d11999 d12001 d12003 d12006 #[[0],[1]] #[[0],[1]])
theorem sharedChecked44 : sharedSource44.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
