import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source380 : OrdinarySource := .inverse (.mix 1 0 d4105 d4105 d4101 d4101 d4101)
theorem checked380 : source380.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source381 : OrdinarySource := .inverse (.mix 1 0 d4119 d4119 d4115 d4115 d4115)
theorem checked381 : source381.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source382 : OrdinarySource := .inverse (.mix 1 0 d4150 d4150 d4141 d4141 d4141)
theorem checked382 : source382.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source383 : OrdinarySource := .inverse (.mix 1 0 d4156 d4156 d4155 d4155 d4155)
theorem checked383 : source383.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source384 : OrdinarySource := .inverse (.mix 1 0 d1858 d1858 d4158 d4158 d4158)
theorem checked384 : source384.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
