import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source600 : OrdinarySource := .inverse (.mix 1 0 d4207 d4207 d5836 d5836 d5836)
theorem checked600 : source600.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source601 : OrdinarySource := .inverse (.mix 1 0 d4247 d4247 d5852 d5852 d5852)
theorem checked601 : source601.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source602 : OrdinarySource := .inverse (.mix 1 0 d5870 d5870 d5864 d5864 d5864)
theorem checked602 : source602.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source603 : OrdinarySource := .inverse (.mix 1 0 d1858 d1858 d5884 d5884 d5884)
theorem checked603 : source603.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source604 : OrdinarySource := .inverse (.mix 1 0 d5895 d5895 d5894 d5894 d5894)
theorem checked604 : source604.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
