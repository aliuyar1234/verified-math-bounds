import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source375 : OrdinarySource := .inverse (.general d4029 d4033 d4040)
theorem checked375 : source375.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source376 : OrdinarySource := .inverse (.general d4043 d4047 d4057)
theorem checked376 : source376.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source377 : OrdinarySource := .inverse (.general d1959 d4061 d4069)
theorem checked377 : source377.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source378 : OrdinarySource := .inverse (.general d4072 d4078 d4089)
theorem checked378 : source378.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source379 : OrdinarySource := .inverse (.mix 1 0 d1599 d1599 d4094 d4094 d4094)
theorem checked379 : source379.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
