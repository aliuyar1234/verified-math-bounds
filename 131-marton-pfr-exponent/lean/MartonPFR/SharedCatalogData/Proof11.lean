import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource55 : SharedSource := .rule 14 (.cyclic d12127 d12129 d12131 d12133 d12136 #[[0],[1]] #[[0],[1]])
theorem sharedChecked55 : sharedSource55.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource56 : SharedSource := .rule 24 (.cyclic d12138 d12140 d12142 d12144 d12147 #[[0],[1]] #[[0],[1]])
theorem sharedChecked56 : sharedSource56.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource57 : SharedSource := .rule 11 (.cyclic d12150 d12152 d12154 d12156 d12159 #[[0],[1]] #[[0],[1]])
theorem sharedChecked57 : sharedSource57.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource58 : SharedSource := .rule 21 (.cyclic d12161 d12163 d12165 d12167 d12170 #[[0],[1]] #[[0],[1]])
theorem sharedChecked58 : sharedSource58.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource59 : SharedSource := .rule 31 (.cyclic d12172 d12174 d12176 d12178 d12181 #[[0],[1]] #[[0],[1]])
theorem sharedChecked59 : sharedSource59.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
