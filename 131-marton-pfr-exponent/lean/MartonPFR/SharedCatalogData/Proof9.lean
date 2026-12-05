import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource45 : SharedSource := .rule 16 (.cyclic d12008 d12010 d12012 d12014 d12017 #[[0],[1]] #[[0],[1]])
theorem sharedChecked45 : sharedSource45.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource46 : SharedSource := .rule 26 (.cyclic d12019 d12021 d12023 d12025 d12028 #[[0],[1]] #[[0],[1]])
theorem sharedChecked46 : sharedSource46.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource47 : SharedSource := .rule 13 (.cyclic d12031 d12033 d12035 d12037 d12041 #[[0],[1]] #[[0],[1]])
theorem sharedChecked47 : sharedSource47.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource48 : SharedSource := .rule 23 (.cyclic d12043 d12045 d12047 d12049 d12053 #[[0],[1]] #[[0],[1]])
theorem sharedChecked48 : sharedSource48.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource49 : SharedSource := .rule 10 (.cyclic d12055 d12057 d12059 d12061 d12065 #[[0],[1]] #[[0],[1]])
theorem sharedChecked49 : sharedSource49.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
