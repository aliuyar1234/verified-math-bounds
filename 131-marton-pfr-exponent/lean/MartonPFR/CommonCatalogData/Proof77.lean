import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source385 : OrdinarySource := .inverse (.mix 1 0 d4175 d4175 d4171 d4171 d4171)
theorem checked385 : source385.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source386 : OrdinarySource := .inverse (.mix 1 0 d4193 d4193 d4187 d4187 d4187)
theorem checked386 : source386.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source387 : OrdinarySource := .inverse (.mix 1 0 d4207 d4207 d4202 d4202 d4202)
theorem checked387 : source387.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source388 : OrdinarySource := .inverse (.mix 1 0 d4226 d4226 d4221 d4221 d4221)
theorem checked388 : source388.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source389 : OrdinarySource := .inverse (.mix 1 0 d4247 d4247 d4240 d4240 d4240)
theorem checked389 : source389.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
