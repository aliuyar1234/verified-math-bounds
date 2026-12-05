import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source605 : OrdinarySource := .inverse (.mix 1 0 d5910 d5910 d5905 d5905 d5905)
theorem checked605 : source605.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source606 : OrdinarySource := .inverse (.mix 1 0 d5927 d5927 d5922 d5922 d5922)
theorem checked606 : source606.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source607 : OrdinarySource := .inverse (.mix 1 0 d5938 d5938 d5934 d5934 d5934)
theorem checked607 : source607.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source608 : OrdinarySource := .inverse (.mix 1 0 d4252 d4252 d5940 d5940 d5940)
theorem checked608 : source608.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source609 : OrdinarySource := .inverse (.mix 1 0 d5955 d5955 d5950 d5950 d5950)
theorem checked609 : source609.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
