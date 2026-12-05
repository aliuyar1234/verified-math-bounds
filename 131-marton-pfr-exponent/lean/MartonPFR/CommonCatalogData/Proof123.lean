import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source615 : OrdinarySource := .inverse (.mix 1 0 d4156 d4156 d6047 d6047 d6047)
theorem checked615 : source615.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source616 : OrdinarySource := .inverse (.mix 1 0 d6056 d6056 d6054 d6054 d6054)
theorem checked616 : source616.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source617 : OrdinarySource := .inverse (.mix 1 0 d1705 d1705 d6064 d6064 d6064)
theorem checked617 : source617.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source618 : OrdinarySource := .inverse (.mix 1 0 d6079 d6079 d6074 d6074 d6074)
theorem checked618 : source618.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source619 : OrdinarySource := .rule 10 0 (.cyclic d6081 d6083 d6085 d6087 d6088 #[[0]] #[[0]])
theorem checked619 : source619.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
