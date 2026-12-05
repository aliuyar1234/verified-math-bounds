import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource60 : SharedSource := .rule 8 (.cyclic d12183 d12185 d12187 d12189 d12192 #[[0],[1]] #[[0],[1]])
theorem sharedChecked60 : sharedSource60.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource61 : SharedSource := .rule 18 (.cyclic d12194 d12196 d12198 d12200 d12204 #[[0],[1]] #[[0],[1]])
theorem sharedChecked61 : sharedSource61.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource62 : SharedSource := .rule 28 (.cyclic d12206 d12208 d12210 d12212 d12215 #[[0],[1]] #[[0],[1]])
theorem sharedChecked62 : sharedSource62.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource63 : SharedSource := .rule 15 (.cyclic d12217 d12219 d12221 d12223 d12227 #[[0],[1]] #[[0],[1]])
theorem sharedChecked63 : sharedSource63.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource64 : SharedSource := .rule 17 (.cyclic d12231 d12233 d12235 d12237 d12240 #[[16],[0,1,16],[0,2,16],[0,3,16],[0,4,16],[0,5,16],[0,6,16],[0,7,16],[0,8,16],[0,9,16],[0,10,16],[0,11,16],[0,12,16],[0,13,16],[0,14,16],[0,16],[15]] #[[0,15],[1,15],[2,15],[3,15],[4,15],[5,15],[6,15],[7,15],[8,15],[9,15],[10,15],[11,15],[12,15],[13,15],[14,15],[16],[0]])
theorem sharedChecked64 : sharedSource64.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
