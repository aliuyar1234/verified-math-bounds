import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source185 : OrdinarySource := .inverse (.mix 1 0 d1789 d1789 d1785 d1785 d1785)
theorem checked185 : source185.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source186 : OrdinarySource := .inverse (.mix 1 0 d1804 d1804 d1799 d1799 d1799)
theorem checked186 : source186.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source187 : OrdinarySource := .inverse (.mix 1 0 d1827 d1827 d1819 d1819 d1819)
theorem checked187 : source187.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source188 : OrdinarySource := .inverse (.mix 1 0 d1841 d1841 d1836 d1836 d1836)
theorem checked188 : source188.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source189 : OrdinarySource := .inverse (.mix 1 0 d1855 d1855 d1851 d1851 d1851)
theorem checked189 : source189.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
