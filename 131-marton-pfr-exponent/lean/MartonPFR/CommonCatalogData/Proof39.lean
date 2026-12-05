import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source195 : OrdinarySource := .inverse (.mix 1 1 d1959 d1986 d1936 d1971 d1981)
theorem checked195 : source195.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source196 : OrdinarySource := .inverse (.mix 1 1 d2020 d2024 d1996 d2006 d2016)
theorem checked196 : source196.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source197 : OrdinarySource := .inverse (.mix 1 1 d2020 d1986 d1996 d2031 d2041)
theorem checked197 : source197.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source198 : OrdinarySource := .rule 31 0 (.cyclic d2044 d2048 d2060 d2066 d2069 #[[27],[0,1,27],[0,2,27],[0,3,27],[0,4,27],[0,5,27],[0,6,27],[0,7,27],[0,8,27],[0,9,27],[0,10,27],[0,11,27],[0,12,27],[0,13,27],[0,14,27],[0,15,27],[0,16,27],[0,17,27],[0,18,27],[0,19,27],[0,20,27],[0,21,27],[0,22,27],[0,23,27],[0,24,27],[0,25,27],[0,26,27],[0,27]] #[[0,27],[1,27],[2,27],[3,27],[4,27],[5,27],[6,27],[7,27],[8,27],[9,27],[10,27],[11,27],[12,27],[13,27],[14,27],[15,27],[16,27],[17,27],[18,27],[19,27],[20,27],[21,27],[22,27],[23,27],[24,27],[25,27],[26,27],[0]])
theorem checked198 : source198.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source199 : OrdinarySource := .rule 4 0 (.cyclic d2073 d2077 d2081 d2082 d2083 #[[1],[0,1]] #[[0,1],[0]])
theorem checked199 : source199.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
