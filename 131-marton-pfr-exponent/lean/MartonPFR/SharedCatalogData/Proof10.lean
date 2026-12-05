import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource50 : SharedSource := .rule 20 (.cyclic d12067 d12069 d12071 d12073 d12076 #[[0],[1]] #[[0],[1]])
theorem sharedChecked50 : sharedSource50.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource51 : SharedSource := .rule 30 (.cyclic d12078 d12080 d12082 d12084 d12088 #[[0],[1]] #[[0],[1]])
theorem sharedChecked51 : sharedSource51.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource52 : SharedSource := .rule 7 (.cyclic d12090 d12092 d12094 d12096 d12100 #[[0],[1]] #[[0],[1]])
theorem sharedChecked52 : sharedSource52.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource53 : SharedSource := .rule 17 (.cyclic d12102 d12104 d12107 d12109 d12113 #[[0],[1]] #[[0],[1]])
theorem sharedChecked53 : sharedSource53.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource54 : SharedSource := .rule 27 (.cyclic d12115 d12117 d12119 d12121 d12125 #[[0],[1]] #[[0],[1]])
theorem sharedChecked54 : sharedSource54.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
